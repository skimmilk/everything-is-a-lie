/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.MonoKanSpectrum
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.GenEMSpectrumCohomology

/-!
# Strict Representability of Mod-2 Cohomology by Generalized EM Kan Spectra

Establishes strict representability of `𝒜`-module maps `freeAFType g ⟶ H^*(E; 𝔽₂)` by
`KanSpectrumMap E (genEMKanSpectrum g)` whenever `HasInjectiveStructMaps E`:

1. `NormReducedCochain`, `NormReducedCocycle`, `stepNormCochain`, and `stepNormCochain_surjective`.
2. `coherentNormCocycleLift`: inductively lifts every spectrum cohomology class `c ∈ H^d(E; 𝔽₂)`
   to a strictly compatible sequence of normalized reduced cocycles `α_n`.
3. `genEMRepresentMap` and `genEM_representability`: realizes any
   `φ : AHom (freeAFType g) (kanSpectrumMod2Cohomology E)` as `(kanSpectrumMod2CohomologyMap f) ∘ eval`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism SimplicialOrderFaces Mod2CapProduct
  NormalizedCochains SimplicialEM SimplicialEMLoop KanLoop KanHomotopy KanLoopPi
  KanSpectrumHofib KanSpectra KanSpectrumEM KanSpectrumGenEM ReducedSSetCohomology
  SpectrumCohomology HF2Cohomology GenEMCohomology MonoKanSpectrum
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.GenEMRepresentability

private lemma neg_one_pow_zsmul_zmod2 (k : ℕ) (x : ZMod 2) : (-1 : ℤ) ^ k • x = x := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, one_zsmul]
  · rw [h.neg_one_pow, neg_one_zsmul, zmod2_neg_eq]

private def predSimp {k m : ℕ} (φ : (Δ[k + 1] : SSet.{0}) _⦋m⦌) (h : ∀ a : Fin (m + 1), φ a ≠ 0) :
    (Δ[k] : SSet.{0}) _⦋m⦌ :=
  SSet.stdSimplex.objMk.{0} (m := op ⦋m⦌)
    ⟨fun a => (φ a).pred (h a), fun _ _ hab => by
      change (φ _).1 - 1 ≤ (φ _).1 - 1; exact Nat.sub_le_sub_right (SSet.stdSimplex.monotone_apply φ hab) 1⟩

/-! ### 1. Normalized Reduced Cochains and Transition Surjectivity -/

/-- Normalized reduced `m`-cochains on `(X, x₀)`. -/
abbrev NormReducedCochain (X : SSet.{0}) (x₀ : X _⦋0⦌) (m : ℕ) :
    Submodule (ZMod 2) (Mod2Cochain X m) :=
  ReducedCochain X x₀ m ⊓ NormCochain X m

/-- Normalized reduced `m`-cocycles on `(X, x₀)`. -/
abbrev NormReducedCocycle (X : SSet.{0}) (x₀ : X _⦋0⦌) (m : ℕ) :
    Submodule (ZMod 2) (Mod2Cochain X m) :=
  ReducedCocycle X x₀ m ⊓ NormCochain X m

private lemma constSimplex_mem_degenerate (X : SSet.{0}) (x₀ : X _⦋0⦌) (m : ℕ) :
    constSimplex X x₀ ⦋m + 1⦌ ∈ X.degenerate (m + 1) :=
  ⟨0, Nat.succ_pos m, toZero ⦋m + 1⦌, x₀, rfl⟩

private lemma degenerate_zero_empty (X : SSet.{0}) (σ : X _⦋0⦌) : σ ∉ X.degenerate 0 := by
  rintro ⟨m, hm, _⟩; omega

private def ssetCohEquiv (X : SSet.{0}) (m : ℕ) :
    Mod2CapProduct.Cohomology X m ≃ₗ[ZMod 2] SimplicialOrderFaces.Cohomology (ofSSet X) m :=
  Submodule.quotEquivOfEq _ _ (by
    ext ⟨α, hα⟩; cases m with
    | zero =>
      simp only [Mod2CapProduct.coboundaries, SimplicialOrderFaces.CoboundaryInCocycle,
        SimplicialOrderFaces.Coboundary, Submodule.comap_bot, Submodule.ker_subtype]
      constructor <;> intro h <;> exact Subtype.ext (congrArg Subtype.val h)
    | succ m' =>
      constructor
      · rintro ⟨β, hβ⟩; exact ⟨β, congrArg Subtype.val hβ⟩
      · rintro ⟨β, hβ⟩; exact ⟨β, Subtype.ext hβ⟩)

private lemma normReducedCocycle_exists (X : SSet.{0}) (x₀ : X _⦋0⦌) (m : ℕ)
    (u : ReducedCohomology X x₀ m) :
    ∃ α : NormReducedCocycle X x₀ m, reducedCohomologyMk X x₀ m ⟨α.1, α.2.1⟩ = u := by
  cases m with
  | zero =>
    refine Submodule.Quotient.induction_on _ u fun α => ?_
    exact ⟨⟨α.1, α.2, fun σ hσ => absurd hσ (degenerate_zero_empty X σ)⟩, rfl⟩
  | succ m' =>
    let q : NormCohomology X (m' + 1) :=
      (normCohomologyEquiv X (m' + 1)).symm ((ssetCohEquiv X (m' + 1)).symm (reducedToAbs X x₀ (m' + 1) u))
    obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ q
    have hred : α.1.1 ∈ ReducedCochain X x₀ (m' + 1) := α.1.2 _ (constSimplex_mem_degenerate X x₀ m')
    refine ⟨⟨α.1.1, ⟨hred, congrArg Subtype.val α.2⟩, α.1.2⟩, reducedToAbs_injective X x₀ (m' + 1) ?_⟩
    apply (ssetCohEquiv X (m' + 1)).symm.injective
    have h1 : normCohomologyEquiv X (m' + 1) (normCohomologyMk X (m' + 1) α) =
        (ssetCohEquiv X (m' + 1)).symm (reducedToAbs X x₀ (m' + 1) u) := by
      change normCohomologyEquiv X (m' + 1) (Submodule.Quotient.mk α) = _
      rw [hα, LinearEquiv.apply_symm_apply]
    exact h1

private lemma normReducedCoboundary_exists (X : SSet.{0}) (x₀ : X _⦋0⦌) (m : ℕ)
    (α : NormReducedCocycle X x₀ (m + 1)) (h0 : reducedCohomologyMk X x₀ (m + 1) ⟨α.1, α.2.1⟩ = 0) :
    ∃ β : NormReducedCochain X x₀ m, SimplicialOrderFaces.coboundary (ofSSet X) m β.1 = α.1 := by
  let αN : normCocycles X (m + 1) := ⟨⟨α.1, α.2.2⟩, Subtype.ext α.2.1.2⟩
  have hN0 : normCohomologyMk X (m + 1) αN = 0 := (normCohomologyEquiv X (m + 1)).injective (by
    rw [map_zero]
    change (ssetCohEquiv X (m + 1)).symm (reducedToAbs X x₀ (m + 1) (reducedCohomologyMk X x₀ (m + 1) ⟨α.1, α.2.1⟩)) = 0
    rw [h0, map_zero, map_zero])
  obtain ⟨β, hβ⟩ := (Submodule.Quotient.mk_eq_zero (normCoboundaries X (m + 1))).mp hN0
  cases m with
  | zero =>
    let β' : Mod2Cochain X 0 := fun σ => β.1 σ + β.1 x₀
    refine ⟨⟨β', by
      change β.1 (constSimplex X x₀ ⦋0⦌) + β.1 x₀ = 0; rw [constSimplex_zero, Mod2CapProduct.zmod2_add_self],
      fun σ hσ => absurd hσ (degenerate_zero_empty X σ)⟩, ?_⟩
    funext σ; change ∑ i : Fin 2, (β.1 (X.δ i σ) + β.1 x₀) = α.1 σ
    have hβσ : ∑ i : Fin 2, β.1 (X.δ i σ) = α.1 σ := congrFun (congrArg (fun z : normCocycles X 1 => z.1.1) hβ) σ
    rw [Fin.sum_univ_two] at hβσ ⊢; rw [← hβσ]
    calc (β.1 (X.δ 0 σ) + β.1 x₀) + (β.1 (X.δ 1 σ) + β.1 x₀)
        = (β.1 (X.δ 0 σ) + β.1 (X.δ 1 σ)) + (β.1 x₀ + β.1 x₀) := by abel
      _ = β.1 (X.δ 0 σ) + β.1 (X.δ 1 σ) := by rw [Mod2CapProduct.zmod2_add_self, add_zero]
  | succ m' =>
    exact ⟨⟨β.1, β.2 _ (constSimplex_mem_degenerate X x₀ m'), β.2⟩,
      congrArg (fun z : normCocycles X (m' + 2) => z.1.1) hβ⟩

private lemma shiftMap_σ_eq {m : ℕ} (k : Fin (m + 1)) :
    shiftMap (SimplexCategory.σ k) = SimplexCategory.σ k.succ := by
  ext i; refine Fin.cases rfl (fun a => ?_) i
  change (k.predAbove a).1 + 1 = (k.succ.predAbove a.succ).1
  simp only [Fin.predAbove]
  split_ifs with h1 h2 h3
  · have ha : 0 < a.1 := by
      have : k.1 < a.1 := h1; omega
    simp only [Fin.val_pred, Fin.val_succ]; omega
  · exfalso; apply h2
    change k.1 + 1 < a.1 + 1
    have : k.1 < a.1 := h1; omega
  · exfalso; apply h1
    change k.1 < a.1
    have : k.1 + 1 < a.1 + 1 := h3; omega
  · rfl

/-- Spectrum transition map on normalized reduced cochains: `α ↦ (σ ↦ α ((E.structMap n) σ).1)`. -/
def stepNormCochain (E : KanSpectrum) (n m : ℕ) :
    NormReducedCochain (E.space (n + 1)) (E.base (n + 1)) (m + 1) →ₗ[ZMod 2]
      NormReducedCochain (E.space n) (E.base n) m where
  toFun α := ⟨fun σ => α.1 (((E.structMap n).app (op ⦋m⦌) σ).1),
    by change α.1 (((E.structMap n).app (op ⦋m⦌) (constSimplex (E.space n) (E.base n) ⦋m⦌)).1) = 0
       rw [map_constSimplex (E.structMap n) (E.structMap_base n) m]
       exact (loopCochain (E.space (n + 1)) (E.base (n + 1)) m ⟨α.1, α.2.1⟩).2,
    by intro σ hσ
       cases m with
       | zero => exact absurd hσ (degenerate_zero_empty _ _)
       | succ m' =>
         rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hσ; rcases hσ with ⟨k, τ, rfl⟩
         have hnat : ((E.structMap n).app (op ⦋m' + 1⦌) ((E.space n).σ k τ)).1 =
             (E.space (n + 1)).map (shiftMap (SimplexCategory.σ k)).op (((E.structMap n).app (op ⦋m'⦌) τ).1) :=
           congrArg Subtype.val (ConcreteCategory.congr_hom ((E.structMap n).naturality (SimplexCategory.σ k).op) τ)
         change α.1 (((E.structMap n).app (op ⦋m' + 1⦌) ((E.space n).σ k τ)).1) = 0
         rw [hnat, shiftMap_σ_eq]; exact α.2.2 _ ((E.space (n + 1)).σ_mem_degenerate k.succ _)⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl

lemma stepNormCochain_surjective (E : KanSpectrum) (hInj : HasInjectiveStructMaps E) (n m : ℕ) :
    Function.Surjective (stepNormCochain E n m) := by
  intro β
  let f := fun σ : (E.space n) _⦋m⦌ => ((E.structMap n).app (op ⦋m⦌) σ).1
  have hf_inj : Function.Injective f := fun σ₁ σ₂ h => hInj n (op ⦋m⦌) (Subtype.ext h)
  let αfun : Mod2Cochain (E.space (n + 1)) (m + 1) := fun τ => if h : ∃ σ, f σ = τ then β.1 h.choose else 0
  have hα_norm : αfun ∈ NormCochain (E.space (n + 1)) (m + 1) := by
    intro τ hτ; rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hτ; rcases hτ with ⟨j, w, rfl⟩
    dsimp only [αfun]; split_ifs with hex
    · let σ := hex.choose; have hσ : f σ = (E.space (n + 1)).σ j w := hex.choose_spec
      refine Fin.cases (motive := fun j => f σ = (E.space (n + 1)).σ j w → β.1 σ = 0)
        (fun hσ0 => ?_) (fun k hσk => ?_) j hσ
      · have hw : w = constSimplex (E.space (n + 1)) (E.base (n + 1)) ⦋m⦌ := by
          have h1 : (E.space (n + 1)).δ 0 ((E.space (n + 1)).σ 0 w) = w :=
            ConcreteCategory.congr_hom ((E.space (n + 1)).δ_comp_σ_self (i := 0)) w
          rw [← h1, ← hσ0]; exact ((E.structMap n).app (op ⦋m⦌) σ).2.2
        have hconst : f (constSimplex (E.space n) (E.base n) ⦋m⦌) = (E.space (n + 1)).σ 0 w := by
          change ((E.structMap n).app (op ⦋m⦌) (constSimplex (E.space n) (E.base n) ⦋m⦌)).1 = _
          rw [map_constSimplex (E.structMap n) (E.structMap_base n) m, hw]
          change (E.space (n + 1)).map (shiftMap (toZero ⦋m⦌)).op (constSimplex _ _ ⦋1⦌) =
            (E.space (n + 1)).map (SimplexCategory.σ 0).op (constSimplex _ _ ⦋m⦌)
          rw [constSimplex_map, constSimplex_map]
        rw [hf_inj (hσ0.trans hconst.symm)]; exact β.2.1
      · cases m with
        | zero => exact Fin.elim0 k
        | succ m' =>
          have hσ_deg : σ = (E.space n).σ k ((E.space n).δ k.castSucc σ) := by
            apply hf_inj; rw [hσk]; symm
            have h1 : f ((E.space n).σ k ((E.space n).δ k.castSucc σ)) =
                (E.space (n + 1)).map (shiftMap (SimplexCategory.σ k)).op (((E.structMap n).app (op ⦋m'⦌) ((E.space n).δ k.castSucc σ)).1) :=
              congrArg Subtype.val (ConcreteCategory.congr_hom ((E.structMap n).naturality (SimplexCategory.σ k).op) ((E.space n).δ k.castSucc σ))
            have h2 : ((E.structMap n).app (op ⦋m'⦌) ((E.space n).δ k.castSucc σ)).1 =
                (E.space (n + 1)).map (shiftMap (SimplexCategory.δ k.castSucc)).op (f σ) :=
              congrArg Subtype.val (ConcreteCategory.congr_hom ((E.structMap n).naturality (SimplexCategory.δ k.castSucc).op) σ)
            rw [h1, h2, shiftMap_σ_eq, shiftMap_δ, hσk]
            change (E.space (n + 1)).σ k.succ ((E.space (n + 1)).δ k.succ.castSucc ((E.space (n + 1)).σ k.succ w)) = _
            have hdσ : (E.space (n + 1)).δ k.succ.castSucc ((E.space (n + 1)).σ k.succ w) = w :=
              ConcreteCategory.congr_hom ((E.space (n + 1)).δ_comp_σ_self (i := k.succ)) w
            rw [hdσ]
          rw [hσ_deg]; exact β.2.2 _ ((E.space n).σ_mem_degenerate k _)
    · rfl
  refine ⟨⟨αfun, hα_norm _ (constSimplex_mem_degenerate _ _ m), hα_norm⟩, Subtype.ext (funext fun σ => ?_)⟩
  change (if h : ∃ σ', f σ' = f σ then β.1 h.choose else 0) = β.1 σ
  have hex : ∃ σ', f σ' = f σ := ⟨σ, rfl⟩
  rw [dif_pos hex]; exact congrArg β.1 (hf_inj hex.choose_spec)

/-! ### 2. Coherent Normalized Cocycle Lifting and Strict Loop Commutation -/

private lemma liftStepAux (E : KanSpectrum) (hInj : HasInjectiveStructMaps E) (n m : ℕ)
    (prev : NormReducedCocycle (E.space n) (E.base n) m)
    (cand : NormReducedCocycle (E.space (n + 1)) (E.base (n + 1)) (m + 1))
    (hcoh : reducedCohomologyMap (E.structMap n) (E.structMap_base n) m
        (loopCohomologyMap (E.space (n + 1)) (E.base (n + 1)) m
          (reducedCohomologyMk _ _ (m + 1) ⟨cand.1, cand.2.1⟩)) =
      reducedCohomologyMk _ _ m ⟨prev.1, prev.2.1⟩) :
    ∃ nxt : NormReducedCocycle (E.space (n + 1)) (E.base (n + 1)) (m + 1),
      reducedCohomologyMk _ _ (m + 1) ⟨nxt.1, nxt.2.1⟩ =
        reducedCohomologyMk _ _ (m + 1) ⟨cand.1, cand.2.1⟩ ∧
      ∀ σ : (E.space n) _⦋m⦌, nxt.1 (((E.structMap n).app (op ⦋m⦌) σ).1) = prev.1 σ := by
  let sc := stepNormCochain E n m ⟨cand.1, cand.2.1.1, cand.2.2⟩
  have hsc_coc : SimplicialOrderFaces.coboundary (ofSSet (E.space n)) m sc.1 = 0 := by
    have hpb : sc.1 = SimplicialOrderFaces.pullback (ofSSetHom (E.structMap n)) m (loopCochain _ _ m ⟨cand.1, cand.2.1.1⟩).1 := rfl
    rw [hpb, ← pullback_coboundary, loopCochain_coboundary]
    funext σ; exact congrFun cand.2.1.2 _
  let diff : NormReducedCocycle (E.space n) (E.base n) m :=
    ⟨sc.1 + prev.1, ⟨add_mem sc.2.1 prev.2.1.1, by
      change SimplicialOrderFaces.coboundary (ofSSet (E.space n)) m (sc.1 + prev.1) = 0
      rw [map_add, hsc_coc, prev.2.1.2, add_zero]⟩, add_mem sc.2.2 prev.2.2⟩
  have hdiff0 : reducedCohomologyMk _ _ m ⟨diff.1, diff.2.1⟩ = 0 := by
    let uprev : ReducedCohomology (E.space n) (E.base n) m :=
      reducedCohomologyMk (E.space n) (E.base n) m ⟨prev.1, prev.2.1⟩
    calc reducedCohomologyMk (E.space n) (E.base n) m ⟨diff.1, diff.2.1⟩
        = reducedCohomologyMk (E.space n) (E.base n) m ⟨sc.1, sc.2.1, hsc_coc⟩ + uprev :=
          map_add (reducedCohomologyMk (E.space n) (E.base n) m) ⟨sc.1, sc.2.1, hsc_coc⟩ ⟨prev.1, prev.2.1⟩
      _ = uprev + uprev := by rw [show reducedCohomologyMk (E.space n) (E.base n) m ⟨sc.1, sc.2.1, hsc_coc⟩ = uprev from hcoh]
      _ = 0 := by rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
  cases m with
  | zero =>
    have hsub : diff.1 = 0 := by
      have hmem := (Submodule.Quotient.mk_eq_zero _).mp hdiff0
      rw [ReducedCoboundaryInCocycle, Submodule.mem_bot] at hmem; exact congrArg Subtype.val hmem
    refine ⟨cand, rfl, fun σ => ?_⟩
    have hσ : cand.1 (((E.structMap n).app (op ⦋0⦌) σ).1) + prev.1 σ = 0 := congrFun hsub σ
    calc cand.1 (((E.structMap n).app (op ⦋0⦌) σ).1)
        = (cand.1 (((E.structMap n).app (op ⦋0⦌) σ).1) + prev.1 σ) + prev.1 σ := by
            rw [add_assoc, Mod2CapProduct.zmod2_add_self, add_zero]
      _ = prev.1 σ := by rw [hσ, zero_add]
  | succ m' =>
    obtain ⟨β, hβ⟩ := normReducedCoboundary_exists (E.space n) (E.base n) m' diff hdiff0
    obtain ⟨γ, hγ⟩ := stepNormCochain_surjective E hInj n m' β
    let dγ : NormReducedCocycle (E.space (n + 1)) (E.base (n + 1)) (m' + 2) :=
      ⟨SimplicialOrderFaces.coboundary (ofSSet (E.space (n + 1))) (m' + 1) γ.1,
       ⟨coboundary_mem_reduced γ.2.1, SimplicialOrderFaces.coboundary_coboundary _ _ _⟩,
       coboundary_mem_normCochain _ _ γ.2.2⟩
    refine ⟨cand + dγ, ?_, fun σ => ?_⟩
    · change reducedCohomologyMk _ _ (m' + 2) (⟨cand.1, cand.2.1⟩ + ⟨dγ.1, dγ.2.1⟩) = _
      have hdγ0 : reducedCohomologyMk (E.space (n + 1)) (E.base (n + 1)) (m' + 2) ⟨dγ.1, dγ.2.1⟩ = 0 :=
        (Submodule.Quotient.mk_eq_zero (ReducedCoboundaryInCocycle (E.space (n + 1)) (E.base (n + 1)) (m' + 2))).mpr ⟨⟨γ.1, γ.2.1⟩, rfl⟩
      rw [map_add, hdγ0, add_zero]
    · have hstep_dγ : dγ.1 (((E.structMap n).app (op ⦋m' + 1⦌) σ).1) = diff.1 σ := by
        rw [← hβ, ← hγ]
        have hpb : (stepNormCochain E n m' γ).1 =
            SimplicialOrderFaces.pullback (ofSSetHom (E.structMap n)) m' (loopCochain _ _ m' ⟨γ.1, γ.2.1⟩).1 := rfl
        rw [hpb, ← pullback_coboundary, loopCochain_coboundary]; rfl
      change cand.1 (((E.structMap n).app (op ⦋m' + 1⦌) σ).1) + dγ.1 (((E.structMap n).app (op ⦋m' + 1⦌) σ).1) = prev.1 σ
      rw [hstep_dγ]; change cand.1 _ + (cand.1 _ + prev.1 σ) = prev.1 σ
      rw [← add_assoc, Mod2CapProduct.zmod2_add_self, zero_add]

private lemma coherentNormCocycleLift (E : KanSpectrum) (hInj : HasInjectiveStructMaps E) (d : ℕ)
    (c : (kanSpectrumMod2Cohomology E).carrier d) :
    ∃ α : ∀ n, NormReducedCocycle (E.space n) (E.base n) (d + n),
      (∀ n, reducedCohomologyMk _ _ (d + n) ⟨(α n).1, (α n).2.1⟩ = c.1 n) ∧
      (∀ n σ, (α (n + 1)).1 (((E.structMap n).app (op ⦋d + n⦌) σ).1) = (α n).1 σ) := by
  have hrep : ∀ n, ∃ a : NormReducedCocycle (E.space n) (E.base n) (d + n),
      reducedCohomologyMk _ _ (d + n) ⟨a.1, a.2.1⟩ = c.1 n := fun n => normReducedCocycle_exists _ _ (d + n) (c.1 n)
  choose a ha using hrep
  let step : ∀ (n : ℕ) (p : { x : NormReducedCocycle (E.space n) (E.base n) (d + n) //
      reducedCohomologyMk _ _ (d + n) ⟨x.1, x.2.1⟩ = c.1 n }),
      { y : { x : NormReducedCocycle (E.space (n + 1)) (E.base (n + 1)) (d + (n + 1)) //
          reducedCohomologyMk _ _ (d + (n + 1)) ⟨x.1, x.2.1⟩ = c.1 (n + 1) } //
        ∀ σ : (E.space n) _⦋d + n⦌, y.1.1 (((E.structMap n).app (op ⦋d + n⦌) σ).1) = p.1.1 σ } := fun n p => by
    have hcoh : reducedCohomologyMap (E.structMap n) (E.structMap_base n) (d + n)
        (loopCohomologyMap (E.space (n + 1)) (E.base (n + 1)) (d + n)
          (reducedCohomologyMk _ _ (d + n + 1) ⟨(a (n + 1)).1, (a (n + 1)).2.1⟩)) =
        reducedCohomologyMk _ _ (d + n) ⟨p.1.1, p.1.2.1⟩ := by
      rw [p.2, ← c.2 n, ← ha (n + 1)]; rfl
    have hex := liftStepAux E hInj n (d + n) p.1 (a (n + 1)) hcoh
    exact ⟨⟨hex.choose, hex.choose_spec.1.trans (ha (n + 1))⟩, hex.choose_spec.2⟩
  let seq : ∀ n, { x : NormReducedCocycle (E.space n) (E.base n) (d + n) //
      reducedCohomologyMk _ _ (d + n) ⟨x.1, x.2.1⟩ = c.1 n } :=
    Nat.rec ⟨a 0, ha 0⟩ fun n prev => (step n prev).1
  exact ⟨fun n => (seq n).1, fun n => (seq n).2, fun n σ => (step n (seq n)).2 σ⟩

private lemma normCocycle_loop_comm {X Y : SSet.{0}} {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (σ : X ⟶ kanLoopSpace Y y₀) (m : ℕ)
    (α : NormReducedCocycle X x₀ m) (β : NormReducedCocycle Y y₀ (m + 1))
    (hstep : ∀ τ : X _⦋m⦌, β.1 ((σ.app (op ⦋m⦌) τ).1) = α.1 τ) :
    let fα : X ⟶ simplicialEM (ZMod 2) m :=
      (simplicialEMHomEquivCocycles (ZMod 2) X m).symm ⟨α.1, (simEM_coboundary_eq_mod2 X m α.1).trans α.2.1.2⟩
    let fβ : Y ⟶ simplicialEM (ZMod 2) (m + 1) :=
      (simplicialEMHomEquivCocycles (ZMod 2) Y (m + 1)).symm ⟨β.1, (simEM_coboundary_eq_mod2 Y (m + 1) β.1).trans β.2.1.2⟩
    σ ≫ kanLoopMap fβ (Subtype.ext (funext fun φ => by
      change β.1 (Y.map (SSet.stdSimplex.objEquiv φ).op y₀) = 0
      rw [show Y.map (SSet.stdSimplex.objEquiv φ).op y₀ = constSimplex Y y₀ ⦋m + 1⦌ by
        have : SSet.stdSimplex.objEquiv φ = toZero ⦋m + 1⦌ := by ext i; exact congrArg Fin.val (Fin.eq_zero _)
        rw [this]; rfl]; exact β.2.1.1)) = fα ≫ emLoopMap (ZMod 2) m := by
  intro fα fβ; ext q x; apply Subtype.ext; apply Subtype.ext; funext φ
  change β.1 (Y.map (SSet.stdSimplex.objEquiv φ).op (σ.app q x).1) =
    ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
      (if h : ∀ a : Fin (m + 1), (Δ[q.unop.len + 1].δ i φ) a ≠ 0 then
        α.1 (X.map (SSet.stdSimplex.objEquiv (predSimp (Δ[q.unop.len + 1].δ i φ) h)).op x) else 0)
  simp_rw [neg_one_pow_zsmul_zmod2]
  by_cases h0 : φ 0 ≠ 0
  · have hall : ∀ a : Fin (m + 2), φ a ≠ 0 := fun a ha =>
      h0 (le_antisymm (ha ▸ SSet.stdSimplex.monotone_apply φ (Fin.zero_le a)) (Fin.zero_le _))
    let ψ : ⦋m + 1⦌ ⟶ q.unop := SimplexCategory.mkHom
      ⟨fun a => (φ a).pred (hall a), fun _ _ hab => by
        change (φ _).1 - 1 ≤ (φ _).1 - 1; exact Nat.sub_le_sub_right (SSet.stdSimplex.monotone_apply φ hab) 1⟩
    have hfac : SSet.stdSimplex.objEquiv φ = ψ ≫ SimplexCategory.δ (0 : Fin (q.unop.len + 2)) := by
      ext a; change (φ a).1 = ((φ a).pred (hall a)).1 + 1; simp [Fin.val_pred]
      have : (φ a).1 ≠ 0 := fun h => hall a (Fin.ext h); omega
    have hL : β.1 (Y.map (SSet.stdSimplex.objEquiv φ).op (σ.app q x).1) = 0 := by
      rw [hfac, op_comp, Y.map_comp]
      change β.1 (Y.map ψ.op (faceZero (σ.app q x).1)) = 0
      rw [(σ.app q x).2.2, constSimplex_map]; exact β.2.1.1
    have hR : ∑ i : Fin (m + 2), (if h : ∀ a : Fin (m + 1), (Δ[q.unop.len + 1].δ i φ) a ≠ 0 then
          α.1 (X.map (SSet.stdSimplex.objEquiv (predSimp (Δ[q.unop.len + 1].δ i φ) h)).op x) else 0) = 0 := by
      have hterm : ∀ i : Fin (m + 2), (if h : ∀ a : Fin (m + 1), (Δ[q.unop.len + 1].δ i φ) a ≠ 0 then
            α.1 (X.map (SSet.stdSimplex.objEquiv (predSimp (Δ[q.unop.len + 1].δ i φ) h)).op x) else 0) =
          α.1 (X.δ i (X.map ψ.op x)) := fun i => by
        have hi : ∀ a : Fin (m + 1), (Δ[q.unop.len + 1].δ i φ) a ≠ 0 := fun a => hall (i.succAbove a)
        rw [dif_pos hi]
        have hcomp : SSet.stdSimplex.objEquiv (predSimp (Δ[q.unop.len + 1].δ i φ) hi) = SimplexCategory.δ i ≫ ψ := by ext a; rfl
        rw [hcomp, op_comp, X.map_comp]; rfl
      simp_rw [hterm]; exact congrFun α.2.1.2 (X.map ψ.op x)
    exact hL.trans hR.symm
  · push Not at h0
    by_cases h1 : φ 1 = 0
    · let ψ : ⦋m⦌ ⟶ ⦋q.unop.len + 1⦌ := SimplexCategory.mkHom
        ⟨fun a => φ a.succ, fun _ _ hab => SSet.stdSimplex.monotone_apply φ (Fin.succ_le_succ_iff.mpr hab)⟩
      have hfac : SSet.stdSimplex.objEquiv φ = SimplexCategory.σ (0 : Fin (m + 1)) ≫ ψ := by
        ext a; refine Fin.cases (by change (φ 0).1 = (φ 1).1; rw [h0, h1]) (fun b => ?_) a
        change (φ b.succ).1 = (φ ((0 : Fin (m + 1)).predAbove b.succ).succ).1
        have : (0 : Fin (m + 1)).predAbove b.succ = b := by simp [Fin.predAbove]
        rw [this]
      have hL : β.1 (Y.map (SSet.stdSimplex.objEquiv φ).op (σ.app q x).1) = 0 := by
        rw [hfac, op_comp, Y.map_comp]; exact β.2.2 _ (Y.σ_mem_degenerate 0 _)
      have hR : ∑ i : Fin (m + 2), (if h : ∀ a : Fin (m + 1), (Δ[q.unop.len + 1].δ i φ) a ≠ 0 then
            α.1 (X.map (SSet.stdSimplex.objEquiv (predSimp (Δ[q.unop.len + 1].δ i φ) h)).op x) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => dif_neg (Fin.cases
          (motive := fun i => ¬ ∀ a : Fin (m + 1), (Δ[q.unop.len + 1].δ i φ) a ≠ 0)
          (fun h => h 0 h1) (fun _ h => h 0 h0) i)
      exact hL.trans hR.symm
    · have hsucc : ∀ a : Fin (m + 1), φ a.succ ≠ 0 := fun a ha =>
        h1 (le_antisymm (ha ▸ SSet.stdSimplex.monotone_apply φ (Fin.succ_le_succ_iff.mpr (Fin.zero_le a))) (Fin.zero_le _))
      let ψ : ⦋m⦌ ⟶ q.unop := SimplexCategory.mkHom
        ⟨fun a => (φ a.succ).pred (hsucc a), fun _ _ hab => by
          change (φ _).1 - 1 ≤ (φ _).1 - 1; exact Nat.sub_le_sub_right (SSet.stdSimplex.monotone_apply φ (Fin.succ_le_succ_iff.mpr hab)) 1⟩
      have hfac : SSet.stdSimplex.objEquiv φ = shiftMap ψ := by
        ext a; refine Fin.cases (congrArg Fin.val h0) (fun b => ?_) a
        change (φ b.succ).1 = ((φ b.succ).pred (hsucc b)).1 + 1; simp [Fin.val_pred]
        have : (φ b.succ).1 ≠ 0 := fun h => hsucc b (Fin.ext h); omega
      have hnat : Y.map (shiftMap ψ).op ((σ.app q x).1) = (σ.app (op ⦋m⦌) (X.map ψ.op x)).1 := by
        have h := congrArg Subtype.val (ConcreteCategory.congr_hom (σ.naturality (X := op q.unop) (Y := op ⦋m⦌) ψ.op) x)
        exact h.symm
      have hL : β.1 (Y.map (SSet.stdSimplex.objEquiv φ).op (σ.app q x).1) = α.1 (X.map ψ.op x) := by
        rw [hfac, hnat]; exact hstep (X.map ψ.op x)
      rw [hL, Fin.sum_univ_succ]
      have h0' : ∀ a : Fin (m + 1), (Δ[q.unop.len + 1].δ 0 φ) a ≠ 0 := fun a => hsucc a
      have hrest : ∑ r : Fin (m + 1), (if h : ∀ a : Fin (m + 1), (Δ[q.unop.len + 1].δ r.succ φ) a ≠ 0 then
            α.1 (X.map (SSet.stdSimplex.objEquiv (predSimp (Δ[q.unop.len + 1].δ r.succ φ) h)).op x) else 0) = 0 :=
        Finset.sum_eq_zero fun r _ => dif_neg fun hr => hr 0 h0
      rw [dif_pos h0', hrest, add_zero]
      exact congrArg α.1 (congrArg (fun u : ⦋m⦌ ⟶ q.unop => X.map u.op x) (by ext a; rfl))

/-! ### 3. `genEMRepresentMap` and `genEM_representability` -/

/-- Explicit strict `KanSpectrumMap E (genEMKanSpectrum g)` realizing `φ : AHom (freeAFType g) (H^*(E; 𝔽₂))`. -/
def genEMRepresentMap (E : KanSpectrum) (hInj : HasInjectiveStructMaps E) (g : ℕ → ℕ)
    (φ : AHom (freeAFType g) (kanSpectrumMod2Cohomology E)) :
    KanSpectrumMap E (genEMKanSpectrum g) := by
  let cls : ∀ d, Fin (g d) → (kanSpectrumMod2Cohomology E).carrier d :=
    fun d i => φ.toFun d (freeAFTypeGen g d i)
  have hlift : ∀ d (i : Fin (g d)), ∃ α : ∀ n, NormReducedCocycle (E.space n) (E.base n) (d + n),
      (∀ n, reducedCohomologyMk _ _ (d + n) ⟨(α n).1, (α n).2.1⟩ = (cls d i).1 n) ∧
      (∀ n σ, (α (n + 1)).1 (((E.structMap n).app (op ⦋d + n⦌) σ).1) = (α n).1 σ) :=
    fun d i => coherentNormCocycleLift E hInj d (cls d i)
  let α : ∀ d (i : Fin (g d)) n, NormReducedCocycle (E.space n) (E.base n) (d + n) :=
    fun d i => (hlift d i).choose
  let castEM : ∀ {a b : ℕ} (_ : a = b), simplicialEM (ZMod 2) a ⟶ simplicialEM (ZMod 2) b :=
    fun h => h ▸ 𝟙 _
  let fComp : ∀ n d (i : Fin (g d)), E.space n ⟶ simplicialEM (ZMod 2) (n + d) := fun n d i =>
    (simplicialEMHomEquivCocycles (ZMod 2) (E.space n) (d + n)).symm
      ⟨(α d i n).1, (simEM_coboundary_eq_mod2 _ _ _).trans (α d i n).2.1.2⟩ ≫ castEM (add_comm d n)
  refine {
    level := fun n =>
      { app := fun q => TypeCat.ofHom fun x d i => (fComp n d i).app q x
        naturality := fun _ _ ψ => by ext x; funext d i; exact ConcreteCategory.congr_hom ((fComp n d i).naturality ψ) x }
    level_base := fun n => funext fun d => funext fun i => by
      have h0 : ∀ {a b : ℕ} (hab : a = b) (α0 : NormReducedCocycle (E.space n) (E.base n) a),
          ((simplicialEMHomEquivCocycles (ZMod 2) (E.space n) a).symm
            ⟨α0.1, (simEM_coboundary_eq_mod2 _ _ _).trans α0.2.1.2⟩ ≫ castEM hab).app (op ⦋0⦌) (E.base n) =
          simplicialEMBase (ZMod 2) b := by
        rintro _ _ rfl α0; apply Subtype.ext; funext φ
        change α0.1 ((E.space n).map (SSet.stdSimplex.objEquiv φ).op (E.base n)) = 0
        have : SSet.stdSimplex.objEquiv φ = toZero _ := by ext a; exact congrArg Fin.val (Fin.eq_zero _)
        rw [this]; exact α0.2.1.1
      exact h0 (add_comm d n) (α d i n)
    comm := fun n => by
      ext q x; apply Subtype.ext; funext d i
      have hcomm_aux : ∀ {a b c : ℕ} (h1 : d + n = a) (h2 : d + (n + 1) = b) (h3 : a + 1 = c) (h4 : b = c),
          ((simplicialEMHomEquivCocycles (ZMod 2) (E.space (n + 1)) (d + (n + 1))).symm
            ⟨(α d i (n + 1)).1, (simEM_coboundary_eq_mod2 _ _ _).trans (α d i (n + 1)).2.1.2⟩ ≫
            castEM (h2.trans h4)).app (op (shiftObj q.unop)) (((E.structMap n).app q x).1) =
          (castEM h3).app (op (shiftObj q.unop)) (((emLoopMap (ZMod 2) a).app q
            (((simplicialEMHomEquivCocycles (ZMod 2) (E.space n) (d + n)).symm
              ⟨(α d i n).1, (simEM_coboundary_eq_mod2 _ _ _).trans (α d i n).2.1.2⟩ ≫ castEM h1).app q x)).1) := by
        rintro _ _ _ rfl _ rfl rfl
        exact congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app
          (normCocycle_loop_comm (E.structMap n) (d + n) (α d i n) (α d i (n + 1)) ((hlift d i).choose_spec.2 n)) q) x)
      exact hcomm_aux (add_comm d n) (add_comm d (n + 1)) (by omega) rfl }

/-- **Strict Representability Theorem for `genEMKanSpectrum g`:** for any `KanSpectrum E` with
injective structure maps and any `𝒜`-module map `φ : freeAFType g ⟶ H^*(E; 𝔽₂)`, the induced map
on mod-2 spectrum cohomology of `genEMRepresentMap E hInj g φ` realizes `φ`. -/
theorem genEM_representability (E : KanSpectrum) (hInj : HasInjectiveStructMaps E) (g : ℕ → ℕ)
    (φ : AHom (freeAFType g) (kanSpectrumMod2Cohomology E)) :
    (kanSpectrumMod2CohomologyMap (genEMRepresentMap E hInj g φ)).comp (genEMFreeAFTypeEval g) = φ := by
  apply (freeAFTypeHomEquiv g (kanSpectrumMod2Cohomology E)).injective
  funext d i
  have hgen : (genEMFreeAFTypeEval g).toFun d (freeAFTypeGen g d i) = genEMFundClass g d i :=
    congrFun (congrFun ((freeAFTypeHomEquiv g _).apply_symm_apply (genEMFundClass g)) d) i
  change (kanSpectrumMod2CohomologyMap (genEMRepresentMap E hInj g φ)).toFun d
      ((genEMFreeAFTypeEval g).toFun d (freeAFTypeGen g d i)) = φ.toFun d (freeAFTypeGen g d i)
  rw [hgen]; apply Subtype.ext; funext n
  let castEM : ∀ {a b : ℕ} (_ : a = b), simplicialEM (ZMod 2) a ⟶ simplicialEM (ZMod 2) b := fun h => h ▸ 𝟙 _
  have hproj_eq : ∀ {a b : ℕ} (hab : a = b) (α0 : NormReducedCocycle (E.space n) (E.base n) a)
      (h0 : ((simplicialEMHomEquivCocycles (ZMod 2) (E.space n) a).symm
          ⟨α0.1, (simEM_coboundary_eq_mod2 _ _ _).trans α0.2.1.2⟩ ≫ castEM hab).app (op ⦋0⦌) (E.base n) =
        simplicialEMBase (ZMod 2) b),
      gradCast (M := ReducedCohomology (E.space n) (E.base n)) hab.symm
        (reducedCohomologyMap ((simplicialEMHomEquivCocycles (ZMod 2) (E.space n) a).symm
            ⟨α0.1, (simEM_coboundary_eq_mod2 _ _ _).trans α0.2.1.2⟩ ≫ castEM hab) h0 b (emFundClassReduced b)) =
        reducedCohomologyMk (E.space n) (E.base n) a ⟨α0.1, α0.2.1⟩ := by
    rintro a _ rfl α0 h0; apply congrArg (reducedCohomologyMk _ _ a); apply Subtype.ext; funext σ
    change α0.1 ((E.space n).map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋a⦌))).op σ) = α0.1 σ
    rw [Equiv.apply_symm_apply, op_id, (E.space n).map_id]; rfl
  have hL : ((kanSpectrumMod2CohomologyMap (genEMRepresentMap E hInj g φ)).toFun d (genEMFundClass g d i)).1 n =
      gradCast (M := ReducedCohomology (E.space n) (E.base n)) (add_comm n d)
        (reducedCohomologyMap ((genEMRepresentMap E hInj g φ).level n ≫ genEMSpaceProj g n d i)
          (congrArg ((genEMSpaceProj g n d i).app (op ⦋0⦌)) ((genEMRepresentMap E hInj g φ).level_base n)) (n + d)
          (emFundClassReduced (n + d))) := by
    have hgrad : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (y : ReducedCohomology (genEMSpace g n) (genEMSpaceBase g n) m₁),
        reducedCohomologyMap ((genEMRepresentMap E hInj g φ).level n) ((genEMRepresentMap E hInj g φ).level_base n) m₂
          (gradCast (M := ReducedCohomology (genEMSpace g n) (genEMSpaceBase g n)) h y) =
        gradCast (M := ReducedCohomology (E.space n) (E.base n)) h
          (reducedCohomologyMap ((genEMRepresentMap E hInj g φ).level n) ((genEMRepresentMap E hInj g φ).level_base n) m₁ y) := by
      rintro _ _ rfl _; rfl
    exact (hgrad (add_comm n d) _).trans
      (congrArg (gradCast (M := ReducedCohomology (E.space n) (E.base n)) (add_comm n d))
        (Submodule.Quotient.induction_on _ (emFundClassReduced (n + d)) fun _ => rfl))
  rw [hL]
  exact (hproj_eq (add_comm d n) _ _).trans ((coherentNormCocycleLift E hInj d (φ.toFun d (freeAFTypeGen g d i))).choose_spec.1 n)

/-- Concrete sanity check: representing `genEMFreeAFTypeEval g` on `genEMKanSpectrum g` produces a
strict `KanSpectrumMap` inducing the identity on `H^*(genEMKanSpectrum g; 𝔽₂)`. -/
theorem genEMRepresentability_sanity (g : ℕ → ℕ) :
    kanSpectrumMod2CohomologyMap (genEMRepresentMap (genEMKanSpectrum g)
      (genEMKanSpectrum_hasInjectiveStructMaps g) g (genEMFreeAFTypeEval g)) =
    AHom.id (kanSpectrumMod2Cohomology (genEMKanSpectrum g)) := by
  have h := genEM_representability (genEMKanSpectrum g) (genEMKanSpectrum_hasInjectiveStructMaps g) g (genEMFreeAFTypeEval g)
  apply AHom.ext; funext k; apply LinearMap.ext; intro x
  have hinv : (genEMFreeAFTypeEval g).toFun k ((genEMFreeAFTypeEvalInv g).toFun k x) = x :=
    LinearMap.congr_fun (congrFun (congrArg AHom.toFun (genEMFreeAFTypeEval_comp_inv g)) k) x
  have hrep : (kanSpectrumMod2CohomologyMap (genEMRepresentMap (genEMKanSpectrum g)
        (genEMKanSpectrum_hasInjectiveStructMaps g) g (genEMFreeAFTypeEval g))).toFun k
      ((genEMFreeAFTypeEval g).toFun k ((genEMFreeAFTypeEvalInv g).toFun k x)) =
      (genEMFreeAFTypeEval g).toFun k ((genEMFreeAFTypeEvalInv g).toFun k x) :=
    LinearMap.congr_fun (congrFun (congrArg AHom.toFun h) k) _
  rwa [hinv] at hrep

end SymmetryPhysics.Topology.GeometricBordism.GenEMRepresentability
