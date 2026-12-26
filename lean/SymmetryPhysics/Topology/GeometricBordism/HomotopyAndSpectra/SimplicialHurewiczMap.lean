/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialHurewiczCore
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Eilenberg Deformation Retraction and Face-Index Multiplication Shifting

For any `(m - 1)`-connected Kan complex `(F, f₀)`, this module constructs the strong deformation
retraction onto the `m`-th Eilenberg subcomplex `eilenbergSub F f₀ m` by skeletal induction on
`skeletonOfMono`, proving it induces isomorphisms on all simplicial homotopy groups and simplicial
cohomology groups. It also proves face-index shifting for `PtSimplex.MulStruct`, showing that a
`MulStruct` at any face index `k : Fin (n + 1)` witnesses multiplication in `kanPi X x₀ (n + 1)`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz

open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM

/-! ### 1. Eilenberg Strong Deformation Retraction -/

section EilenbergRetract

/-- Promote a `Group` whose multiplication is commutative to a `CommGroup` without changing the
underlying group structure. -/
abbrev commGroupOfMulComm {G : Type*} [Group G] (hcomm : ∀ a b : G, a * b = b * a) :
    CommGroup G :=
  { ‹Group G› with mul_comm := hcomm }

/-- **Eilenberg Strong Deformation Retraction:** if `F` is an `(m - 1)`-connected Kan complex,
there exist `r : F ⟶ eilenbergSub F f₀ m` and a homotopy `H : F ⊗ Δ[1] ⟶ F` rel
`eilenbergSub F f₀ m` from `𝟙 F` to `r ≫ (eilenbergSub F f₀ m).ι`. -/
theorem eilenbergRetract {F : SSet.{0}} [KanComplex F] (f₀ : F _⦋0⦌) (m : ℕ)
    (hconn : ∀ k < m, Subsingleton (kanPi F f₀ k)) :
    ∃ (r : F ⟶ eilenbergSub F f₀ m) (H : F ⊗ Δ[1] ⟶ F),
      (eilenbergSub F f₀ m).ι ≫ r = 𝟙 _ ∧
      ι₀ ≫ H = 𝟙 F ∧ ι₁ ≫ H = r ≫ (eilenbergSub F f₀ m).ι ∧
      ((eilenbergSub F f₀ m).ι ▷ Δ[1]) ≫ H = fst _ _ ≫ (eilenbergSub F f₀ m).ι := by
  let E := eilenbergSub F f₀ m
  let S := skeletonOfMono E.ι
  have hS0 : S 0 = E := by
    rw [skeletonOfMono_zero]; ext ⟨⟨q⟩⟩ σ
    simp [Subcomplex.range]
  have hE_le : ∀ d : ℕ, E ≤ S d := fun d => hS0 ▸ S.monotone (Nat.zero_le d)
  let Data (d : ℕ) := { H : (S d : SSet.{0}) ⊗ Δ[1] ⟶ F //
    ι₀ ≫ H = (S d).ι ∧
    (∀ q (x : (S d : SSet.{0}) _⦋q⦌), (ι₁ ≫ H).app (op ⦋q⦌) x ∈ E.obj (op ⦋q⦌)) ∧
    ((Subcomplex.homOfLE (hE_le d) ▷ Δ[1]) ≫ H = fst _ _ ≫ E.ι) }
  let step : ∀ d (H : Data d),
      { H' : Data (d + 1) // (relativeCellComplexOfMono.r E.ι d ▷ Δ[1]) ≫ H'.1 = H.1 } := by
    intro d ⟨Hd, hHd0, hHd1, hHdE⟩
    have cellFill : ∀ c : relativeCellComplexOfMono.Cell E.ι d,
        ∃ Hc : Δ[d] ⊗ Δ[1] ⟶ F,
          ι₀ ≫ Hc = c.map ∧
          (∂Δ[d].ι ▷ Δ[1]) ≫ Hc = ((c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t E.ι d) ▷ Δ[1]) ≫ Hd ∧
          (∀ q (σ : Δ[d] _⦋q⦌), (ι₁ ≫ Hc).app (op ⦋q⦌) σ ∈ E.obj (op ⦋q⦌)) := by
      intro c
      let hb : (∂Δ[d] : SSet.{0}) ⊗ Δ[1] ⟶ F :=
        ((c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t E.ι d) ▷ Δ[1]) ≫ Hd
      have hcomm : ∂Δ[d].ι ≫ c.map = ι₀ ≫ hb := by
        dsimp only [hb]; rw [ι₀_comp_assoc, hHd0]
        exact (c.ι_t_ι_eq_ι_l_b_ι.trans (by simp [c.ι_b_ι])).symm
      by_cases hdm : d < m
      · obtain _ | d' := d
        · let s : F.PtSimplex 0 f₀ := { map := c.map, comm := by ext }
          obtain ⟨R⟩ := kanPiMk_eq_iff.mp ((hconn 0 hdm).elim (kanPiMk RelativeMorphism.const) (kanPiMk s))
          let HL := relStruct_last_to_homotopy_symm R
          refine ⟨HL.h, HL.h₀, ?_, fun q σ => ?_⟩
          · ext ⟨⟨q⟩⟩ ⟨⟨x, hmem⟩, _⟩
            exact False.elim (hmem fun i => ⟨0, Fin.ext (by
              have hi := i.2; have hx := ((stdSimplex.asOrderHom x) 0).2; omega)⟩)
          · rw [HL.h₁]; exact eilenbergSub_const_mem F f₀ m q
        · obtain ⟨K, hK0, hKb⟩ := exists_cylinder_fill c.map hb hcomm
          have hu_b : ∂Δ[d' + 1].ι ≫ (ι₁ ≫ K) = SSet.const f₀ := by
            ext ⟨⟨q⟩⟩ ⟨σ, hσ⟩
            obtain ⟨j, σ', rfl⟩ : ∃ (j : Fin (d' + 2)) (σ' : Δ[d'] _⦋q⦌),
                (stdSimplex.δ j).app (op ⦋q⦌) σ' = σ := by
              have hns : ¬∀ x : Fin (d' + 2), ∃ a : Fin (q + 1),
                  (stdSimplex.objEquiv σ).toOrderHom a = x := hσ
              push Not at hns; obtain ⟨j, hj⟩ := hns
              obtain ⟨ψ, hψ⟩ : ∃ ψ : ⦋q⦌ ⟶ ⦋d'⦌, stdSimplex.objEquiv σ = ψ ≫ SimplexCategory.δ j := by
                let ψ : ⦋q⦌ ⟶ ⦋d'⦌ := SimplexCategory.Hom.mk ⟨fun a =>
                  if h : ((stdSimplex.objEquiv σ).toOrderHom a).1 < j.1 then
                    ⟨((stdSimplex.objEquiv σ).toOrderHom a).1, by
                      have := j.2; change _ < d' + 1; omega⟩
                  else ⟨((stdSimplex.objEquiv σ).toOrderHom a).1 - 1, by
                    have h1 : ((stdSimplex.objEquiv σ).toOrderHom a).1 < d' + 2 :=
                      ((stdSimplex.objEquiv σ).toOrderHom a).2
                    change _ < d' + 1; omega⟩,
                  fun a b hab => by
                    have hm := (stdSimplex.objEquiv σ).toOrderHom.monotone hab
                    have ha : ((stdSimplex.objEquiv σ).toOrderHom a).1 ≠ j.1 := fun h => hj a (Fin.ext h)
                    have hb' : ((stdSimplex.objEquiv σ).toOrderHom b).1 ≠ j.1 := fun h => hj b (Fin.ext h)
                    change (if h : _ then _ else _ : Fin (d' + 1)).1 ≤ (if h : _ then _ else _ : Fin (d' + 1)).1
                    split_ifs <;> dsimp only <;> omega⟩
                refine ⟨ψ, ?_⟩
                ext a
                have ha : ((stdSimplex.objEquiv σ).toOrderHom a).1 ≠ j.1 := fun h => hj a (Fin.ext h)
                have hlt2 : ((stdSimplex.objEquiv σ).toOrderHom a).1 < d' + 2 :=
                  ((stdSimplex.objEquiv σ).toOrderHom a).2
                change ((stdSimplex.objEquiv σ).toOrderHom a).1 = (j.succAbove (ψ.toOrderHom a)).1
                by_cases hlt : ((stdSimplex.objEquiv σ).toOrderHom a).1 < j.1
                · have hv : (ψ.toOrderHom a).1 = ((stdSimplex.objEquiv σ).toOrderHom a).1 := by
                    change (if h : ((stdSimplex.objEquiv σ).toOrderHom a).1 < j.1 then _ else _ : Fin (d' + 1)).1 = _
                    rw [dif_pos hlt]
                  rw [Fin.succAbove_of_castSucc_lt _ _ (by change (ψ.toOrderHom a).1 < j.1; omega)]; exact hv.symm
                · have hv : (ψ.toOrderHom a).1 = ((stdSimplex.objEquiv σ).toOrderHom a).1 - 1 := by
                    change (if h : ((stdSimplex.objEquiv σ).toOrderHom a).1 < j.1 then _ else _ : Fin (d' + 1)).1 = _
                    rw [dif_neg hlt]
                  rw [Fin.succAbove_of_le_castSucc _ _ (by change j.1 ≤ (ψ.toOrderHom a).1; omega)]
                  change _ = (ψ.toOrderHom a).1 + 1; omega
              exact ⟨j, stdSimplex.objEquiv.symm ψ, by
                apply stdSimplex.objEquiv.injective
                change ψ ≫ SimplexCategory.δ j = stdSimplex.objEquiv σ
                exact hψ.symm⟩
            let topj : (∂Δ[d' + 1] : SSet.{0}) _⦋d'⦌ :=
              (boundary.ι j).app (op ⦋d'⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋d'⦌))
            have hδmem : (ι₁ ≫ hb).app (op ⦋d'⦌) topj = constSimplex f₀ d' :=
              eilenbergSub_eq_const_of_lt (by omega) (hHd1 d' _)
            have hnat := ConcreteCategory.congr_hom ((ι₁ ≫ hb).naturality (stdSimplex.objEquiv σ').op) topj
            have hK1 : (∂Δ[d' + 1].ι ≫ ι₁ ≫ K).app (op ⦋q⦌) ⟨(stdSimplex.δ j).app (op ⦋q⦌) σ', hσ⟩ =
                (ι₁ ≫ hb).app (op ⦋q⦌) ⟨(stdSimplex.δ j).app (op ⦋q⦌) σ', hσ⟩ :=
              ConcreteCategory.congr_hom (NatTrans.congr_app (by rw [← ι₁_comp_assoc, hKb] :
                ∂Δ[d' + 1].ι ≫ ι₁ ≫ K = ι₁ ≫ hb) (op ⦋q⦌)) ⟨(stdSimplex.δ j).app (op ⦋q⦌) σ', hσ⟩
            change (∂Δ[d' + 1].ι ≫ ι₁ ≫ K).app (op ⦋q⦌) ⟨(stdSimplex.δ j).app (op ⦋q⦌) σ', hσ⟩ = _
            rw [hK1]
            have hmap : (∂Δ[d' + 1] : SSet.{0}).map (stdSimplex.objEquiv σ').op topj =
                ⟨(stdSimplex.δ j).app (op ⦋q⦌) σ', hσ⟩ := by
              apply Subtype.ext; apply stdSimplex.objEquiv.injective; ext a; rfl
            rw [← hmap]; change ((∂Δ[d' + 1] : SSet.{0}).map _ ≫ (ι₁ ≫ hb).app (op ⦋q⦌)) topj = _
            rw [hnat]; change F.map (stdSimplex.objEquiv σ').op ((ι₁ ≫ hb).app (op ⦋d'⦌) topj) = _
            rw [hδmem]; exact eilenbergSub_const_mem F f₀ (q + 1) d' q (Nat.lt_succ_self q) (stdSimplex.objEquiv σ')
          let u : F.PtSimplex (d' + 1) f₀ :=
            { map := ι₁ ≫ K
              comm := by rw [hu_b]; ext ⟨⟨q⟩⟩ _; rfl }
          obtain ⟨L⟩ := kanPiMk_eq_iff.mp ((hconn (d' + 1) hdm).elim (kanPiMk RelativeMorphism.const) (kanPiMk u))
          let HL := relStruct_last_to_homotopy_symm L
          obtain ⟨Hc, hHc0, hHc1, hHcb⟩ := exists_cylinder_comp K HL.h HL.h₀.symm (by
            rw [HL.rel]; ext ⟨⟨q⟩⟩ ⟨⟨σ, hσ⟩, τ⟩
            exact (ConcreteCategory.congr_hom (NatTrans.congr_app hu_b (op ⦋q⦌)) ⟨σ, hσ⟩).symm)
          refine ⟨Hc, hHc0.trans hK0, hHcb.trans hKb, fun q σ => ?_⟩
          rw [hHc1, HL.h₁]; exact eilenbergSub_const_mem F f₀ m q
      · obtain ⟨K, hK0, hKb⟩ := exists_cylinder_fill c.map hb hcomm
        refine ⟨K, hK0, hKb, fun q σ k hk φ => ?_⟩
        have hmemb : (Δ[d]).map φ.op σ ∈ ∂Δ[d].obj (op ⦋k⦌) := by
          intro hs; have hle := Fintype.card_le_of_surjective _ hs; simp at hle; omega
        have hnat : F.map φ.op ((ι₁ ≫ K).app (op ⦋q⦌) σ) = (ι₁ ≫ K).app (op ⦋k⦌) ((Δ[d]).map φ.op σ) :=
          (ConcreteCategory.congr_hom ((ι₁ ≫ K).naturality φ.op) σ).symm
        change F.map φ.op ((ι₁ ≫ K).app (op ⦋q⦌) σ) = _
        rw [hnat]
        have h1 : (ι₁ ≫ K).app (op ⦋k⦌) ((Δ[d]).map φ.op σ) =
            (ι₁ ≫ hb).app (op ⦋k⦌) ⟨(Δ[d]).map φ.op σ, hmemb⟩ :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (by rw [← ι₁_comp_assoc, hKb] :
            ∂Δ[d].ι ≫ ι₁ ≫ K = ι₁ ≫ hb) (op ⦋k⦌)) ⟨(Δ[d]).map φ.op σ, hmemb⟩
        rw [h1]; exact eilenbergSub_eq_const_of_lt hk (hHd1 k _)
    have hpo : IsPushout (relativeCellComplexOfMono.t E.ι d ▷ Δ[1])
        (relativeCellComplexOfMono.l E.ι d ▷ Δ[1])
        (relativeCellComplexOfMono.r E.ι d ▷ Δ[1])
        (relativeCellComplexOfMono.b E.ι d ▷ Δ[1]) :=
      (relativeCellComplexOfMono.isPushout E.ι d).map (MonoidalCategory.tensorRight Δ[1])
    let colS := isColimitOfPreserves (MonoidalCategory.tensorRight Δ[1])
      (coproductIsCoproduct (fun (_ : relativeCellComplexOfMono.Cell E.ι d) => (Δ[d] : SSet.{0})))
    let colP := coproductIsCoproduct (fun (_ : relativeCellComplexOfMono.Cell E.ι d) => (Δ[d] ⊗ Δ[1] : SSet.{0}))
    let bMap : (relativeCellComplexOfMono.sigmaStdSimplex E.ι d) ⊗ Δ[1] ⟶ F :=
      (Limits.IsColimit.coconePointUniqueUpToIso colS colP).hom ≫ Sigma.desc (fun c => (cellFill c).choose)
    have hbMap : ∀ c : relativeCellComplexOfMono.Cell E.ι d,
        (c.ιSigmaStdSimplex ▷ Δ[1]) ≫ bMap = (cellFill c).choose := fun c => by
      dsimp only [bMap]; rw [← Category.assoc]
      have hι : (c.ιSigmaStdSimplex ▷ Δ[1]) ≫ (Limits.IsColimit.coconePointUniqueUpToIso colS colP).hom =
          Sigma.ι (fun (_ : relativeCellComplexOfMono.Cell E.ι d) => (Δ[d] ⊗ Δ[1] : SSet.{0})) c :=
        Limits.IsColimit.comp_coconePointUniqueUpToIso_hom colS colP ⟨c⟩
      rw [hι, Sigma.ι_desc]
    have hsq : (relativeCellComplexOfMono.t E.ι d ▷ Δ[1]) ≫ Hd =
        (relativeCellComplexOfMono.l E.ι d ▷ Δ[1]) ≫ bMap := by
      have hcol := isColimitOfPreserves (MonoidalCategory.tensorRight Δ[1])
        (coproductIsCoproduct (fun (_ : relativeCellComplexOfMono.Cell E.ι d) => (∂Δ[d] : SSet.{0})))
      refine hcol.hom_ext fun ⟨c⟩ => ?_
      change (c.ιSigmaBoundary ▷ Δ[1]) ≫ (relativeCellComplexOfMono.t E.ι d ▷ Δ[1]) ≫ Hd =
          (c.ιSigmaBoundary ▷ Δ[1]) ≫ (relativeCellComplexOfMono.l E.ι d ▷ Δ[1]) ≫ bMap
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, c.ι_l,
          comp_whiskerRight_assoc ∂Δ[d].ι c.ιSigmaStdSimplex, hbMap c, (cellFill c).choose_spec.2.1]
    let Hd' : (S (d + 1) : SSet.{0}) ⊗ Δ[1] ⟶ F := hpo.desc Hd bMap hsq
    have hHd'_r : (relativeCellComplexOfMono.r E.ι d ▷ Δ[1]) ≫ Hd' = Hd := hpo.inl_desc Hd bMap hsq
    have hHd'_b : ∀ c : relativeCellComplexOfMono.Cell E.ι d,
        ((c.ιSigmaStdSimplex ≫ relativeCellComplexOfMono.b E.ι d) ▷ Δ[1]) ≫ Hd' = (cellFill c).choose := fun c => by
      rw [comp_whiskerRight_assoc, hpo.inr_desc Hd bMap hsq, hbMap c]
    refine ⟨⟨Hd', ?_, ?_, ?_⟩, hHd'_r⟩
    · refine (relativeCellComplexOfMono.isPushout E.ι d).hom_ext ?_ ?_
      · rw [← ι₀_comp_assoc, hHd'_r, hHd0]; rfl
      · refine (coproductIsCoproduct _).hom_ext fun ⟨c⟩ => ?_
        change (c.ιSigmaStdSimplex ≫ relativeCellComplexOfMono.b E.ι d) ≫ ι₀ ≫ Hd' =
            c.ιSigmaStdSimplex ≫ relativeCellComplexOfMono.b E.ι d ≫ (S (d + 1)).ι
        rw [← ι₀_comp_assoc, hHd'_b c, (cellFill c).choose_spec.1, c.ι_b_ι]
    · intro q x
      have hx := relativeCellComplexOfMono.range_r_app_union_range_b_app E.ι d (op ⦋q⦌)
      have hmem : x ∈ Set.range ((relativeCellComplexOfMono.r E.ι d).app (op ⦋q⦌)) ∪
          Set.range ((relativeCellComplexOfMono.b E.ι d).app (op ⦋q⦌)) := hx ▸ Set.mem_univ x
      rcases hmem with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (by rw [← ι₁_comp_assoc, hHd'_r] :
            relativeCellComplexOfMono.r E.ι d ≫ ι₁ ≫ Hd' = ι₁ ≫ Hd) (op ⦋q⦌)) y
        exact h1 ▸ hHd1 q y
      · obtain ⟨c, σ, rfl⟩ := relativeCellComplexOfMono.ιSigmaStdSimplex_jointly_surjective y
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (by rw [← ι₁_comp_assoc, hHd'_b c] :
            (c.ιSigmaStdSimplex ≫ relativeCellComplexOfMono.b E.ι d) ≫ ι₁ ≫ Hd' =
            ι₁ ≫ (cellFill c).choose) (op ⦋q⦌)) σ
        exact h1 ▸ (cellFill c).choose_spec.2.2 q σ
    · rw [show Subcomplex.homOfLE (hE_le (d + 1)) =
            Subcomplex.homOfLE (hE_le d) ≫ relativeCellComplexOfMono.r E.ι d from rfl,
          comp_whiskerRight_assoc, hHd'_r, hHdE]
  let H0 : Data 0 :=
    ⟨fst _ _ ≫ (S 0).ι,
     by ext ⟨⟨q⟩⟩ x; rfl,
     fun q x => hS0 ▸ x.2,
     by ext ⟨⟨q⟩⟩ ⟨x, τ⟩; rfl⟩
  have hrec : ∃ recSeq : ∀ d : ℕ, Data d, ∀ d₁ d₂ (h : d₁ ≤ d₂),
      (Subcomplex.homOfLE (S.monotone h) ▷ Δ[1]) ≫ (recSeq d₂).1 = (recSeq d₁).1 := by
    let seq : ∀ d : ℕ, Data d := Nat.rec H0 (fun d hd => (step d hd).1)
    refine ⟨seq, fun d₁ d₂ h => ?_⟩
    induction h with
    | refl => rw [show Subcomplex.homOfLE (S.monotone (le_refl d₁)) = 𝟙 _ from rfl,
                  id_whiskerRight, Category.id_comp]
    | @step d h ih =>
      rw [show Subcomplex.homOfLE (S.monotone (Nat.le_succ_of_le h)) =
            Subcomplex.homOfLE (S.monotone h) ≫ relativeCellComplexOfMono.r E.ι d from rfl,
          comp_whiskerRight_assoc, (step d (seq d)).2, ih]
  obtain ⟨recSeq, hcompat⟩ := hrec
  have hcompat_app : ∀ d₁ d₂ (h : d₁ ≤ d₂) (q : SimplexCategoryᵒᵖ) (σ : F.obj q)
      (h1 : σ ∈ (S d₁).obj q) (τ : Δ[1].obj q),
      (recSeq d₂).1.app q ((⟨σ, S.monotone h q h1⟩, τ) : ((S d₂ : SSet.{0}) ⊗ Δ[1]).obj q) =
      (recSeq d₁).1.app q ((⟨σ, h1⟩, τ) : ((S d₁ : SSet.{0}) ⊗ Δ[1]).obj q) := fun d₁ d₂ h q σ h1 τ =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (hcompat d₁ d₂ h) q)
      ((⟨σ, h1⟩, τ) : ((S d₁ : SSet.{0}) ⊗ Δ[1]).obj q)
  let H : F ⊗ Δ[1] ⟶ F :=
    { app := fun q => TypeCat.ofHom fun ⟨σ, τ⟩ =>
        (recSeq (q.unop.len + 1)).1.app q
          ((⟨σ, by rw [skeletonOfMono_obj_eq_top E.ι (Nat.lt_succ_self _)]; trivial⟩, τ) :
            ((S (q.unop.len + 1) : SSet.{0}) ⊗ Δ[1]).obj q)
      naturality := fun p q ψ => by
        ext ⟨σ, τ⟩
        let M := max (p.unop.len + 1) (q.unop.len + 1)
        have hpM : p.unop.len + 1 ≤ M := le_max_left _ _
        have hqM : q.unop.len + 1 ≤ M := le_max_right _ _
        have hσp : σ ∈ (S (p.unop.len + 1)).obj p := by
          rw [skeletonOfMono_obj_eq_top E.ι (Nat.lt_succ_self _)]; trivial
        have hσq : F.map ψ σ ∈ (S (q.unop.len + 1)).obj q := by
          rw [skeletonOfMono_obj_eq_top E.ι (Nat.lt_succ_self _)]; trivial
        have h1 := hcompat_app _ M hpM p σ hσp τ
        have h2 := hcompat_app _ M hqM q (F.map ψ σ) hσq ((Δ[1]).map ψ τ)
        have hnat := ConcreteCategory.congr_hom ((recSeq M).1.naturality ψ)
          ((⟨σ, S.monotone hpM p hσp⟩, τ) : ((S M : SSet.{0}) ⊗ Δ[1]).obj p)
        change (recSeq (q.unop.len + 1)).1.app q
            ((⟨F.map ψ σ, hσq⟩, (Δ[1]).map ψ τ) : ((S (q.unop.len + 1) : SSet.{0}) ⊗ Δ[1]).obj q) =
          F.map ψ ((recSeq (p.unop.len + 1)).1.app p
            ((⟨σ, hσp⟩, τ) : ((S (p.unop.len + 1) : SSet.{0}) ⊗ Δ[1]).obj p))
        rw [← h1, ← h2]; exact hnat }
  have hH0 : ι₀ ≫ H = 𝟙 F := by
    ext ⟨⟨q⟩⟩ σ
    have hσ : σ ∈ (S (q + 1)).obj (op ⦋q⦌) := by
      rw [skeletonOfMono_obj_eq_top E.ι (Nat.lt_succ_self _)]; trivial
    let x : (S (q + 1) : SSet.{0}) _⦋q⦌ := ⟨σ, hσ⟩
    have h1 : (recSeq (q + 1)).1.app (op ⦋q⦌) (ι₀.app (op ⦋q⦌) x) = σ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (recSeq (q + 1)).2.1 (op ⦋q⦌)) x
    have harg : ((⟨σ, hσ⟩, (ι₀.app (op ⦋q⦌) σ).2) : ((S (q + 1) : SSet.{0}) ⊗ Δ[1]).obj (op ⦋q⦌)) =
        ι₀.app (op ⦋q⦌) x := rfl
    change (recSeq (q + 1)).1.app (op ⦋q⦌) ((⟨σ, hσ⟩, (ι₀.app (op ⦋q⦌) σ).2) : _) = σ
    rw [harg]; exact h1
  have hH1_mem : ∀ q (σ : F _⦋q⦌), (ι₁ ≫ H).app (op ⦋q⦌) σ ∈ E.obj (op ⦋q⦌) := fun q σ => by
    have hσ : σ ∈ (S (q + 1)).obj (op ⦋q⦌) := by
      rw [skeletonOfMono_obj_eq_top E.ι (Nat.lt_succ_self _)]; trivial
    let x : (S (q + 1) : SSet.{0}) _⦋q⦌ := ⟨σ, hσ⟩
    have harg : ((⟨σ, hσ⟩, (ι₁.app (op ⦋q⦌) σ).2) : ((S (q + 1) : SSet.{0}) ⊗ Δ[1]).obj (op ⦋q⦌)) =
        ι₁.app (op ⦋q⦌) x := rfl
    change (recSeq (q + 1)).1.app (op ⦋q⦌) ((⟨σ, hσ⟩, (ι₁.app (op ⦋q⦌) σ).2) : _) ∈ E.obj (op ⦋q⦌)
    rw [harg]; exact (recSeq (q + 1)).2.2.1 q x
  let r : F ⟶ E := Subcomplex.lift (ι₁ ≫ H) (by rintro ⟨⟨q⟩⟩ _ ⟨σ, rfl⟩; exact hH1_mem q σ)
  have hHE : (E.ι ▷ Δ[1]) ≫ H = fst _ _ ≫ E.ι := by
    ext ⟨⟨q⟩⟩ ⟨x, τ⟩
    have h1 : (recSeq (q + 1)).1.app (op ⦋q⦌)
        ((⟨x.1, hE_le (q + 1) (op ⦋q⦌) x.2⟩, τ) : ((S (q + 1) : SSet.{0}) ⊗ Δ[1]).obj (op ⦋q⦌)) = x.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (recSeq (q + 1)).2.2.2 (op ⦋q⦌))
        ((x, τ) : ((E : SSet.{0}) ⊗ Δ[1]).obj (op ⦋q⦌))
    exact h1
  refine ⟨r, H, ?_, hH0, rfl, hHE⟩
  rw [← cancel_mono E.ι, Category.assoc, Category.id_comp]
  change E.ι ≫ ι₁ ≫ H = E.ι
  rw [← ι₁_comp_assoc, hHE]; ext ⟨⟨q⟩⟩ x; rfl

/-- The inclusion of the `m`-th Eilenberg subcomplex induces a bijection on `kanPi` in all degrees
for any `(m - 1)`-connected Kan complex. -/
def eilenbergSub_kanPiEquiv {F : SSet.{0}} [KanComplex F] (f₀ : F _⦋0⦌) (m k : ℕ)
    (hconn : ∀ j < m, Subsingleton (kanPi F f₀ j)) :
    kanPi (eilenbergSub F f₀ m) (eilenbergSubBase F f₀ m) k ≃ kanPi F f₀ k := by
  let E := eilenbergSub F f₀ m
  let e₀ := eilenbergSubBase F f₀ m
  let ret := eilenbergRetract f₀ m hconn
  let r := ret.choose; let H := ret.choose_spec.choose
  have hret := ret.choose_spec.choose_spec
  have hE₀ : E.ι.app (op ⦋0⦌) e₀ = f₀ := rfl
  have hr₀ : r.app (op ⦋0⦌) f₀ = e₀ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hret.1 (op ⦋0⦌)) e₀
  refine
    { toFun := kanPiMap E.ι hE₀ k
      invFun := kanPiMap r hr₀ k
      left_inv := fun a => by
        rw [← kanPiMap_comp E.ι hE₀ r hr₀ k a]
        exact Quot.inductionOn a fun s => congrArg kanPiMk
          (RelativeMorphism.ext (by change s.map ≫ E.ι ≫ r = s.map; rw [hret.1, Category.comp_id]))
      right_inv := fun a => by
        rw [← kanPiMap_comp r hr₀ E.ι hE₀ k a]
        have hrE₀ : (r ≫ E.ι).app (op ⦋0⦌) f₀ = f₀ := by simp [hr₀]; rfl
        have hrel : RelativeMorphism.Homotopy (RelativeMorphism.ofSimplex₀ (𝟙 F) f₀ f₀ rfl)
            (RelativeMorphism.ofSimplex₀ (r ≫ E.ι) f₀ f₀ hrE₀) :=
          { h := H, h₀ := hret.2.1, h₁ := hret.2.2.1
            rel := by
              ext ⟨⟨q⟩⟩ ⟨⟨σ, hσ⟩, τ⟩
              have hσ0 : σ = constSimplex f₀ q := by
                obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).mp hσ
                rw [← hφ, show φ = ⦋q⦌.const ⦋0⦌ 0 from by
                  ext i; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (φ.toOrderHom i).2)]
              have h1 : H.app (op ⦋q⦌) (σ, τ) = σ :=
                ConcreteCategory.congr_hom (NatTrans.congr_app hret.2.2.2 (op ⦋q⦌))
                  ((⟨σ, hσ0 ▸ eilenbergSub_const_mem F f₀ m q⟩, τ) : ((E : SSet.{0}) ⊗ Δ[1]).obj (op ⦋q⦌))
              change H.app (op ⦋q⦌) (σ, τ) = constSimplex f₀ q
              rw [h1, hσ0] }
        exact (congrFun (kanPiMap_eq_of_relHomotopy rfl hrE₀ hrel k) a).symm.trans (kanPiMap_id f₀ k a) }

/-- Group isomorphism on `kanPi` in degree `n + 1` induced by `eilenbergSub F f₀ m`. -/
def eilenbergSub_kanPiMulEquiv {F : SSet.{0}} [KanComplex F] (f₀ : F _⦋0⦌) (m n : ℕ)
    (hconn : ∀ j < m, Subsingleton (kanPi F f₀ j)) :
    kanPi (eilenbergSub F f₀ m) (eilenbergSubBase F f₀ m) (n + 1) ≃* kanPi F f₀ (n + 1) :=
  { eilenbergSub_kanPiEquiv f₀ m (n + 1) hconn with
    map_mul' := fun a b => (kanPiMonoidHom (eilenbergSub F f₀ m).ι rfl n).map_mul a b }

/-- Cohomology isomorphism induced by the inclusion of `eilenbergSub F f₀ m`. -/
def eilenbergSub_cohomologyEquiv (G : Type) [AddCommGroup G] {F : SSet.{0}} [KanComplex F]
    (f₀ : F _⦋0⦌) (m k : ℕ) (hconn : ∀ j < m, Subsingleton (kanPi F f₀ j)) :
    SimpCohomology G F k ≃+ SimpCohomology G (eilenbergSub F f₀ m) k := by
  let ret := eilenbergRetract f₀ m hconn
  let r := ret.choose; let H := ret.choose_spec.choose
  have hret := ret.choose_spec.choose_spec
  exact
    { toFun := cohomologyMap G (eilenbergSub F f₀ m).ι k
      invFun := cohomologyMap G r k
      left_inv := fun c => by
        change (cohomologyMap G r k).comp (cohomologyMap G (eilenbergSub F f₀ m).ι k) c = c
        rw [← cohomologyMap_comp, ← cohomologyMap_eq_of_homotopy G H hret.2.1 hret.2.2.1,
            cohomologyMap_id]; rfl
      right_inv := fun c => by
        change (cohomologyMap G (eilenbergSub F f₀ m).ι k).comp (cohomologyMap G r k) c = c
        rw [← cohomologyMap_comp, hret.1, cohomologyMap_id]; rfl
      map_add' := (cohomologyMap G (eilenbergSub F f₀ m).ι k).map_add }

end EilenbergRetract

/-! ### 2. Face-Index Multiplication Shifting -/

section MulStructShift

/-- Shift a `MulStruct` from face index `k.castSucc` to `k.succ` (swapping factors). -/
private lemma mulStruct_shift {X : SSet.{0}} [KanComplex X] {x₀ : X _⦋0⦌} {n : ℕ}
    {a b c : X.PtSimplex (n + 2) x₀} {k : Fin (n + 1)}
    (m : PtSimplex.MulStruct a b c k.castSucc) :
    Nonempty (PtSimplex.MulStruct b a c k.succ) := by
  let g0 := PtSimplex.MulStruct.mulOne b k.succ
  let g2 := PtSimplex.RelStruct.refl a k.succ.castSucc
  let g4 := PtSimplex.MulStruct.oneMul b k.castSucc
  let miss : Fin (n + 5) := k.succ.castSucc.castSucc.castSucc
  let faces : ∀ (j : Fin (n + 5)) (_ : j ≠ miss), Δ[n + 3] ⟶ X := fun j _ =>
    if j.1 = k.1 then g0.map else if j.1 = k.1 + 2 then g2.map
    else if j.1 = k.1 + 3 then m.map else if j.1 = k.1 + 4 then g4.map else SSet.const x₀
  have hcomp : horn.IsCompatible faces := by
    rw [horn.isCompatible_iff]; intro j l hj hl hjl; dsimp only [faces]
    have hlj : j.1 < l.1 := hjl
    have hj1 : j.1 ≠ k.1 + 1 := fun h => hj (Fin.ext h)
    have hl1 : l.1 ≠ k.1 + 1 := fun h => hl (Fin.ext h)
    by_cases hj0 : j.1 = k.1
    · rw [if_pos hj0, if_neg (by omega)]
      by_cases hl2 : l.1 = k.1 + 2
      · rw [if_pos hl2, show l.pred _ = k.succ.castSucc.castSucc from Fin.ext (by simp; omega),
            show j.castPred _ = k.castSucc.castSucc.castSucc from Fin.ext (by simp; omega),
            g0.δ_castSucc_castSucc_map, g2.δ_map_of_lt _ (by simp [Fin.lt_def])]; rfl
      · by_cases hl3 : l.1 = k.1 + 3
        · rw [if_neg hl2, if_pos hl3, show l.pred _ = k.succ.castSucc.succ from Fin.ext (by simp; omega),
              show j.castPred _ = k.castSucc.castSucc.castSucc from Fin.ext (by simp; omega),
              g0.δ_succ_castSucc_map, m.δ_castSucc_castSucc_map]
        · by_cases hl4 : l.1 = k.1 + 4
          · rw [if_neg hl2, if_neg hl3, if_pos hl4,
                show l.pred _ = k.succ.succ.succ from Fin.ext (by simp; omega),
                show j.castPred _ = k.castSucc.castSucc.castSucc from Fin.ext (by simp; omega),
                g0.δ_succ_succ_map, g4.δ_castSucc_castSucc_map]
          · rw [if_neg hl2, if_neg hl3, if_neg hl4]
            exact g0.δ_map_of_gt _ (by simp [Fin.lt_def]; omega)
    · by_cases hj2 : j.1 = k.1 + 2
      · rw [if_neg hj0, if_pos hj2, if_neg (by omega), if_neg (by omega)]
        by_cases hl3 : l.1 = k.1 + 3
        · rw [if_pos hl3, show l.pred _ = k.succ.castSucc.succ from Fin.ext (by simp; omega),
              show j.castPred _ = k.castSucc.succ.succ from Fin.ext (by simp; omega),
              g2.δ_succ_map, m.δ_succ_succ_map]
        · by_cases hl4 : l.1 = k.1 + 4
          · rw [if_neg hl3, if_pos hl4, show l.pred _ = k.succ.succ.succ from Fin.ext (by simp; omega),
                show j.castPred _ = k.castSucc.succ.succ from Fin.ext (by simp; omega),
                g2.δ_map_of_gt _ (by simp [Fin.lt_def]), g4.δ_succ_succ_map]; rfl
          · rw [if_neg hl3, if_neg hl4]; exact g2.δ_map_of_gt _ (by simp [Fin.lt_def]; omega)
      · by_cases hj3 : j.1 = k.1 + 3
        · rw [if_neg hj0, if_neg hj2, if_pos hj3, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          by_cases hl4 : l.1 = k.1 + 4
          · rw [if_pos hl4, m.δ_map_of_gt _ (by simp [Fin.lt_def]; omega),
                g4.δ_map_of_gt _ (by simp [Fin.lt_def]; omega)]
          · rw [if_neg hl4]; exact m.δ_map_of_gt _ (by simp [Fin.lt_def]; omega)
        · by_cases hj4 : j.1 = k.1 + 4
          · rw [if_neg hj0, if_neg hj2, if_neg hj3, if_pos hj4,
                if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            exact g4.δ_map_of_gt _ (by simp [Fin.lt_def]; omega)
          · rw [if_neg hj0, if_neg hj2, if_neg hj3, if_neg hj4]
            split_ifs with hl0 hl2 hl3 hl4
            · exact (g0.δ_map_of_lt _ (by simp [Fin.lt_def]; omega)).symm
            · exact (g2.δ_map_of_lt _ (by simp [Fin.lt_def]; omega)).symm
            · exact (m.δ_map_of_lt _ (by simp [Fin.lt_def]; omega)).symm
            · exact (g4.δ_map_of_lt _ (by simp [Fin.lt_def]; omega)).symm
            · rfl
  let W := hcomp.liftOfKanComplex
  have hface : ∀ (r : Fin (n + 4)),
      stdSimplex.δ r ≫ stdSimplex.δ miss ≫ W =
        if h : r.1 < k.1 + 1 then
          stdSimplex.δ ⟨k.1, by omega⟩ ≫ faces r.castSucc (fun e => by
            have := congrArg Fin.val e; simp [miss] at this; omega)
        else
          stdSimplex.δ ⟨k.1 + 1, by omega⟩ ≫ faces r.succ (fun e => by
            have := congrArg Fin.val e; simp [miss] at this; omega) := by
    intro r; split_ifs with hr
    · have hne : r.castSucc ≠ miss := fun e => by have := congrArg Fin.val e; simp [miss] at this; omega
      rw [← Category.assoc, stdSimplex_δ_δ_of_lt hr, Category.assoc,
          show miss.pred _ = ⟨k.1, by omega⟩ from Fin.ext (by simp [miss]),
          hcomp.δ_liftOfKanComplex r.castSucc hne]
    · have hne : r.succ ≠ miss := fun e => by have := congrArg Fin.val e; simp [miss] at this; omega
      rw [← Category.assoc, stdSimplex_δ_δ_of_ge (not_lt.mp hr), Category.assoc,
          show miss.castPred _ = ⟨k.1 + 1, by omega⟩ from Fin.ext (by simp [miss]),
          hcomp.δ_liftOfKanComplex r.succ hne]
  refine ⟨⟨stdSimplex.δ miss ≫ W, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hface, dif_neg (by simp)]
    dsimp only [faces]; rw [if_neg (by simp; omega), if_pos (by simp)]; exact g2.δ_castSucc_map
  · rw [hface, dif_neg (by simp)]
    dsimp only [faces]; rw [if_neg (by simp; omega), if_neg (by simp), if_pos (by simp)]; exact m.δ_succ_castSucc_map
  · rw [hface, dif_neg (by simp; omega)]
    dsimp only [faces]
    rw [if_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp), if_pos (by simp)]
    exact g4.δ_succ_castSucc_map
  · intro j hj; have hlt : j.1 < k.1 + 1 := by simpa [Fin.lt_def] using hj
    rw [hface, dif_pos hlt]; dsimp only [faces]
    by_cases h0 : j.castSucc.1 = k.1
    · rw [if_pos h0]; exact g0.δ_map_of_lt _ (by simp [Fin.lt_def])
    · rw [if_neg h0, if_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp; omega)]; rfl
  · intro j hj; have hgt : k.1 + 3 < j.1 := by simpa [Fin.lt_def] using hj
    rw [hface, dif_neg (by omega)]; dsimp only [faces]
    rw [if_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp; omega)]; rfl

/-- Any `PtSimplex.MulStruct a b c k` at any face index `k : Fin (n + 1)` witnesses
`kanPiMk c = kanPiMk a * kanPiMk b` in `kanPi X x₀ (n + 1)`. -/
lemma kanPi_mul_eq_of_mulStruct_any {X : SSet.{0}} [KanComplex X] {x₀ : X _⦋0⦌} {n : ℕ}
    {a b c : X.PtSimplex (n + 1) x₀} {k : Fin (n + 1)}
    (m : PtSimplex.MulStruct a b c k) :
    kanPiMk c = kanPiMk a * kanPiMk b := by
  obtain _ | n := n
  · rw [Fin.eq_zero k] at m
    exact (kanPi_mul_eq_of_mulStruct m).symm
  · suffices h : ∀ d : ℕ, ∀ (k : Fin (n + 2)) (_ : n + 1 - k.1 = d) {a b c : X.PtSimplex (n + 2) x₀},
        PtSimplex.MulStruct a b c k → kanPiMk c = kanPiMk a * kanPiMk b from h (n + 1 - k.1) k rfl m
    intro d; induction d with
    | zero =>
      intro k hk _ _ _ m
      rw [show k = Fin.last (n + 1) from Fin.ext (by have := k.2; simp; omega)] at m
      exact (kanPi_mul_eq_of_mulStruct m).symm
    | succ d ih =>
      intro k hk a b c m
      let k' : Fin (n + 1) := ⟨k.1, by omega⟩
      rw [show k = k'.castSucc from Fin.ext rfl] at m
      obtain ⟨m'⟩ := mulStruct_shift m
      rw [ih k'.succ (by simp [k']; omega) m', mul_comm]

end MulStructShift

end SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz
