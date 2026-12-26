/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinSeamLifting

/-!
# Collar Gluing of 2-Dimensional Spin Structures

Given collar-gluing data `D : GluingData (𝓡 1) ∞ N W₁ W₂`, spin structures `Q₁ : SpinStructure2 W₁`,
`Q₂ : SpinStructure2 W₂`, and a boundary spin-structure isomorphism
`φ : SpinStructure1Iso (Q₁.restrictRight D.c₁) (Q₂.restrictLeft D.c₂)`, constructs the glued
spin structure `SpinStructure2.glue D Q₁ Q₂ φ : SpinStructure2 D.GluedManifold` and proves
boundary restriction isomorphisms for remaining disjoint collars `D.pushCollarLeft` and
`D.pushCollarRight`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

namespace SpinStructure2

section GlueCover

variable {N W₁ W₂ : Type u}
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
  [TopologicalSpace W₁] [T2Space W₁] [CompactSpace W₁] [ChartedSpace H2 W₁] [IsManifold J2 ∞ W₁]
  [TopologicalSpace W₂] [T2Space W₂] [CompactSpace W₂] [ChartedSpace H2 W₂] [IsManifold J2 ∞ W₂]
  (D : GluingData (𝓡 1) ∞ N W₁ W₂) (Q₁ : SpinStructure2.{u} W₁) (Q₂ : SpinStructure2.{u} W₂)
  (φ : SpinStructure1Iso (Q₁.restrictRight D.c₁) (Q₂.restrictLeft D.c₂))

private def glueRel : Q₁.toCover.Total ⊕ Q₂.toCover.Total → Q₁.toCover.Total ⊕ Q₂.toCover.Total → Prop
  | .inl q₁, .inl q₁' => q₁ = q₁'
  | .inr q₂, .inr q₂' => q₂ = q₂'
  | .inl q₁, .inr q₂ => ∃ h₁ : (Q₁.toCover.proj q₁).proj ∈ Set.range D.c₁.bdy,
      (seamMatch D Q₁ Q₂ φ ⟨q₁, h₁⟩).1 = q₂
  | .inr q₂, .inl q₁ => ∃ h₁ : (Q₁.toCover.proj q₁).proj ∈ Set.range D.c₁.bdy,
      (seamMatch D Q₁ Q₂ φ ⟨q₁, h₁⟩).1 = q₂

private lemma glueRel_equiv : Equivalence (glueRel D Q₁ Q₂ φ) where
  refl := fun | .inl _ => rfl | .inr _ => rfl
  symm := by rintro (a | a) (b | b) h <;> first | exact h.symm | exact h
  trans := by
    rintro (a | a) (b | b) (c | c) h₁ h₂
    · exact h₁.trans h₂
    · rcases h₁ with rfl; exact h₂
    · rcases h₁ with ⟨ha, hEq1⟩; rcases h₂ with ⟨hc, hEq2⟩
      exact congrArg Subtype.val ((seamMatch_bijective D Q₁ Q₂ φ).1 (Subtype.ext (hEq1.trans hEq2.symm)))
    · rcases h₂ with rfl; exact h₁
    · rcases h₂ with rfl; exact h₁
    · rcases h₁ with ⟨hb, hEq1⟩; rcases h₂ with ⟨hb', hEq2⟩
      exact hEq1.symm.trans hEq2
    · rcases h₁ with rfl; exact h₂
    · exact h₁.trans h₂

private def glueSetoid : Setoid (Q₁.toCover.Total ⊕ Q₂.toCover.Total) := ⟨glueRel D Q₁ Q₂ φ, glueRel_equiv D Q₁ Q₂ φ⟩
private abbrev glueTotal := Quotient (glueSetoid D Q₁ Q₂ φ)
private def glueInl (q₁ : Q₁.toCover.Total) : glueTotal D Q₁ Q₂ φ := Quotient.mk (glueSetoid D Q₁ Q₂ φ) (.inl q₁)
private def glueInr (q₂ : Q₂.toCover.Total) : glueTotal D Q₁ Q₂ φ := Quotient.mk (glueSetoid D Q₁ Q₂ φ) (.inr q₂)
private lemma glueInl_injective : Injective (glueInl D Q₁ Q₂ φ) := fun _ _ h ↦ Quotient.exact h
private lemma glueInr_injective : Injective (glueInr D Q₁ Q₂ φ) := fun _ _ h ↦ Quotient.exact h

private lemma isOpen_glueTotal_iff (S : Set (glueTotal D Q₁ Q₂ φ)) :
    IsOpen S ↔ IsOpen (glueInl D Q₁ Q₂ φ ⁻¹' S) ∧ IsOpen (glueInr D Q₁ Q₂ φ ⁻¹' S) := by
  change IsOpen ((Quotient.mk (glueSetoid D Q₁ Q₂ φ)) ⁻¹' S) ↔ _; rw [isOpen_sum_iff]; rfl

private def glueProj : glueTotal D Q₁ Q₂ φ → UnitTangentBundle2 D.GluedManifold :=
  Quotient.lift (Sum.elim (pushUT D.ι₁ ∘ Q₁.toCover.proj) (pushUT D.ι₂ ∘ Q₂.toCover.proj)) (by
    rintro (a | a) (b | b) h
    · exact congrArg (pushUT D.ι₁ ∘ Q₁.toCover.proj) h
    · rcases h with ⟨ha, rfl⟩; exact (seamMatch_proj D Q₁ Q₂ φ ⟨a, ha⟩).symm
    · rcases h with ⟨hb, rfl⟩; exact seamMatch_proj D Q₁ Q₂ φ ⟨b, hb⟩
    · exact congrArg (pushUT D.ι₂ ∘ Q₂.toCover.proj) h)

private def glueDeck : glueTotal D Q₁ Q₂ φ → glueTotal D Q₁ Q₂ φ :=
  Quotient.map' (Sum.map Q₁.toCover.deck Q₂.toCover.deck) (by
    rintro (a | a) (b | b) h
    · exact congrArg Q₁.toCover.deck h
    · rcases h with ⟨ha, rfl⟩
      exact ⟨by rw [Q₁.toCover.proj_deck]; exact ha, seamMatch_deck D Q₁ Q₂ φ ⟨a, ha⟩⟩
    · rcases h with ⟨hb, rfl⟩
      exact ⟨by rw [Q₁.toCover.proj_deck]; exact hb, seamMatch_deck D Q₁ Q₂ φ ⟨b, hb⟩⟩
    · exact congrArg Q₂.toCover.deck h)

private lemma continuous_glueProj : Continuous (glueProj D Q₁ Q₂ φ) :=
  Continuous.quotient_lift (((continuous_pushUT_ι₁ D).comp Q₁.toCover.continuous_proj).sumElim
    ((continuous_pushUT_ι₂ D).comp Q₂.toCover.continuous_proj)) _

private lemma continuous_glueDeck : Continuous (glueDeck D Q₁ Q₂ φ) :=
  Continuous.quotient_map' (Q₁.toCover.continuous_deck.sumMap Q₂.toCover.continuous_deck) _

private lemma glueDeck_deck (q : glueTotal D Q₁ Q₂ φ) : glueDeck D Q₁ Q₂ φ (glueDeck D Q₁ Q₂ φ q) = q :=
  Quotient.inductionOn' q fun | .inl q₁ => congrArg (glueInl D Q₁ Q₂ φ) (Q₁.toCover.deck_deck q₁)
                              | .inr q₂ => congrArg (glueInr D Q₁ Q₂ φ) (Q₂.toCover.deck_deck q₂)

private lemma glueDeck_ne (q : glueTotal D Q₁ Q₂ φ) : glueDeck D Q₁ Q₂ φ q ≠ q :=
  Quotient.inductionOn' q fun | .inl q₁ => fun h ↦ Q₁.toCover.deck_ne q₁ (Quotient.exact h)
                              | .inr q₂ => fun h ↦ Q₂.toCover.deck_ne q₂ (Quotient.exact h)

private lemma glueProj_deck (q : glueTotal D Q₁ Q₂ φ) :
    glueProj D Q₁ Q₂ φ (glueDeck D Q₁ Q₂ φ q) = glueProj D Q₁ Q₂ φ q :=
  Quotient.inductionOn' q fun
    | .inl q₁ => show pushUT D.ι₁ (Q₁.toCover.proj (Q₁.toCover.deck q₁)) = pushUT D.ι₁ (Q₁.toCover.proj q₁) by rw [Q₁.toCover.proj_deck]
    | .inr q₂ => show pushUT D.ι₂ (Q₂.toCover.proj (Q₂.toCover.deck q₂)) = pushUT D.ι₂ (Q₂.toCover.proj q₂) by rw [Q₂.toCover.proj_deck]

omit [T2Space N] [CompactSpace N] [T2Space W₁] [CompactSpace W₁] [T2Space W₂] [CompactSpace W₂] in
private lemma range_pushUT_union :
    Set.range (pushUT D.ι₁) ∪ Set.range (pushUT D.ι₂) = univ := by
  ext ⟨z, u⟩; simp only [mem_union, mem_univ, iff_true, range_pushUT_ι₁, range_pushUT_ι₂, mem_preimage]
  induction z using Quotient.inductionOn' with | h x =>
  rcases x with w₁ | w₂
  · exact Or.inl ⟨w₁, rfl⟩
  · exact Or.inr ⟨w₂, rfl⟩

private lemma glueProj_surjective : Surjective (glueProj D Q₁ Q₂ φ) := fun z ↦ by
  have hz : z ∈ Set.range (pushUT D.ι₁) ∪ Set.range (pushUT D.ι₂) := by rw [range_pushUT_union]; trivial
  rcases hz with ⟨z₁, rfl⟩ | ⟨z₂, rfl⟩
  · obtain ⟨q₁, hq₁⟩ := Q₁.toCover.proj_surjective z₁
    exact ⟨glueInl D Q₁ Q₂ φ q₁, congrArg (pushUT D.ι₁) hq₁⟩
  · obtain ⟨q₂, hq₂⟩ := Q₂.toCover.proj_surjective z₂
    exact ⟨glueInr D Q₁ Q₂ φ q₂, congrArg (pushUT D.ι₂) hq₂⟩

private lemma glueFiber_two (q q' : glueTotal D Q₁ Q₂ φ)
    (h : glueProj D Q₁ Q₂ φ q = glueProj D Q₁ Q₂ φ q') :
    q' = q ∨ q' = glueDeck D Q₁ Q₂ φ q := by
  induction q using Quotient.inductionOn' with | h x =>
  induction q' using Quotient.inductionOn' with | h y =>
  rcases x with q₁ | q₂ <;> rcases y with q₁' | q₂'
  · rcases Q₁.toCover.fiber_two q₁ q₁' (injective_pushUT_ι₁ D h) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have hb : D.ι₁ (Q₁.toCover.proj q₁).proj = D.ι₂ (Q₂.toCover.proj q₂').proj := congrArg Bundle.TotalSpace.proj h
    rcases D.ι₁_eq_ι₂_iff.mp hb with ⟨x, hx1, _⟩
    have h1 : (Q₁.toCover.proj q₁).proj ∈ Set.range D.c₁.bdy := ⟨x, hx1.symm⟩
    have hp : Q₂.toCover.proj (seamMatch D Q₁ Q₂ φ ⟨q₁, h1⟩).1 = Q₂.toCover.proj q₂' :=
      injective_pushUT_ι₂ D ((seamMatch_proj D Q₁ Q₂ φ ⟨q₁, h1⟩).trans h)
    rcases Q₂.toCover.fiber_two _ q₂' hp with hEq | hEq
    · exact Or.inl (Quotient.sound ⟨h1, hEq.symm⟩)
    · exact Or.inr (Quotient.sound ⟨by rw [Q₁.toCover.proj_deck]; exact h1,
        (seamMatch_deck D Q₁ Q₂ φ ⟨q₁, h1⟩).trans hEq.symm⟩)
  · have hb : D.ι₁ (Q₁.toCover.proj q₁').proj = D.ι₂ (Q₂.toCover.proj q₂).proj := (congrArg Bundle.TotalSpace.proj h).symm
    rcases D.ι₁_eq_ι₂_iff.mp hb with ⟨x, hx1, _⟩
    have h1 : (Q₁.toCover.proj q₁').proj ∈ Set.range D.c₁.bdy := ⟨x, hx1.symm⟩
    have hp : Q₂.toCover.proj (seamMatch D Q₁ Q₂ φ ⟨q₁', h1⟩).1 = Q₂.toCover.proj q₂ :=
      injective_pushUT_ι₂ D ((seamMatch_proj D Q₁ Q₂ φ ⟨q₁', h1⟩).trans h.symm)
    rcases Q₂.toCover.fiber_two _ q₂ hp with hEq | hEq
    · exact Or.inl (Quotient.sound ⟨h1, hEq.symm⟩)
    · exact Or.inr (Quotient.sound ⟨h1, by rw [hEq, Q₂.toCover.deck_deck]⟩)
  · rcases Q₂.toCover.fiber_two q₂ q₂' (injective_pushUT_ι₂ D h) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma glueProj_local_homeo (q₀ : glueTotal D Q₁ Q₂ φ) :
    ∃ ψ : OpenPartialHomeomorph (glueTotal D Q₁ Q₂ φ) (UnitTangentBundle2 D.GluedManifold),
      q₀ ∈ ψ.source ∧ EqOn (glueProj D Q₁ Q₂ φ) ψ ψ.source := by
  let A₁ : Set (UnitTangentBundle2 D.GluedManifold) := Set.range (pushUT D.ι₁)
  let A₂ : Set (UnitTangentBundle2 D.GluedManifold) := Set.range (pushUT D.ι₂)
  have hce₁ : Topology.IsClosedEmbedding (pushUT D.ι₁) :=
    (continuous_pushUT_ι₁ D).isClosedEmbedding (injective_pushUT_ι₁ D)
  have hce₂ : Topology.IsClosedEmbedding (pushUT D.ι₂) :=
    (continuous_pushUT_ι₂ D).isClosedEmbedding (injective_pushUT_ι₂ D)
  have hA₁c : IsClosed A₁ := hce₁.isClosed_range
  have hA₂c : IsClosed A₂ := hce₂.isClosed_range
  let inv₁ : A₁ → UnitTangentBundle2 W₁ := (Equiv.ofInjective (pushUT D.ι₁) (injective_pushUT_ι₁ D)).symm
  let inv₂ : A₂ → UnitTangentBundle2 W₂ := (Equiv.ofInjective (pushUT D.ι₂) (injective_pushUT_ι₂ D)).symm
  have hinv₁_cont : Continuous inv₁ :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective (pushUT D.ι₁) (injective_pushUT_ι₁ D))
      (Continuous.subtype_mk (continuous_pushUT_ι₁ D) _)).continuous_symm
  have hinv₂_cont : Continuous inv₂ :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective (pushUT D.ι₂) (injective_pushUT_ι₂ D))
      (Continuous.subtype_mk (continuous_pushUT_ι₂ D) _)).continuous_symm
  have hinv₁_apply : ∀ z : A₁, pushUT D.ι₁ (inv₁ z) = z.1 := fun z ↦
    congrArg Subtype.val ((Equiv.ofInjective (pushUT D.ι₁) (injective_pushUT_ι₁ D)).apply_symm_apply z)
  have hinv₂_apply : ∀ z : A₂, pushUT D.ι₂ (inv₂ z) = z.1 := fun z ↦
    congrArg Subtype.val ((Equiv.ofInjective (pushUT D.ι₂) (injective_pushUT_ι₂ D)).apply_symm_apply z)
  have hinv₁_left : ∀ (z₁ : UnitTangentBundle2 W₁) (h : pushUT D.ι₁ z₁ ∈ A₁), inv₁ ⟨pushUT D.ι₁ z₁, h⟩ = z₁ :=
    fun z₁ _ ↦ injective_pushUT_ι₁ D (hinv₁_apply _)
  have hinv₂_left : ∀ (z₂ : UnitTangentBundle2 W₂) (h : pushUT D.ι₂ z₂ ∈ A₂), inv₂ ⟨pushUT D.ι₂ z₂, h⟩ = z₂ :=
    fun z₂ _ ↦ injective_pushUT_ι₂ D (hinv₂_apply _)
  have hmem₁ : ∀ z₁, pushUT D.ι₁ z₁ ∈ A₁ := fun z₁ ↦ ⟨z₁, rfl⟩
  have hmem₂ : ∀ z₂, pushUT D.ι₂ z₂ ∈ A₂ := fun z₂ ↦ ⟨z₂, rfl⟩
  have hA₁₂_eq : ∀ z : UnitTangentBundle2 D.GluedManifold,
      z ∈ A₁ ∩ A₂ ↔ ∃ (h₁ : z ∈ A₁), (inv₁ ⟨z, h₁⟩).proj ∈ Set.range D.c₁.bdy := fun z ↦ by
    constructor
    · rintro ⟨h₁, ⟨z₂, hz₂⟩⟩
      have hb : D.ι₁ (inv₁ ⟨z, h₁⟩).proj = D.ι₂ z₂.proj :=
        (congrArg Bundle.TotalSpace.proj (hinv₁_apply ⟨z, h₁⟩)).trans (congrArg Bundle.TotalSpace.proj hz₂.symm)
      rcases D.ι₁_eq_ι₂_iff.mp hb with ⟨x, hx1, _⟩; exact ⟨h₁, x, hx1.symm⟩
    · rintro ⟨h₁, ⟨x, hxb⟩⟩
      refine ⟨h₁, ?_⟩
      change z ∈ Set.range (pushUT D.ι₂)
      rw [range_pushUT_ι₂]; refine ⟨D.c₂.bdy x, ?_⟩
      change D.ι₂ (D.c₂.bdy x) = z.proj
      rw [← D.ι₁_bdy_eq_ι₂_bdy, hxb]; exact congrArg Bundle.TotalSpace.proj (hinv₁_apply ⟨z, h₁⟩)
  induction q₀ using Quotient.inductionOn' with | h x₀ =>
  by_cases hseam : glueProj D Q₁ Q₂ φ (Quotient.mk _ x₀) ∈ A₁ ∩ A₂
  · -- Seam case: `q₀ = glueInl q₁* = glueInr q₂*`
    rcases (hA₁₂_eq _).mp hseam with ⟨h1_mem, h1_bdy⟩
    obtain ⟨q₁, hq₁_proj⟩ := Q₁.toCover.proj_surjective (inv₁ ⟨glueProj D Q₁ Q₂ φ (Quotient.mk _ x₀), h1_mem⟩)
    have hq₁_p : glueProj D Q₁ Q₂ φ (glueInl D Q₁ Q₂ φ q₁) = glueProj D Q₁ Q₂ φ (Quotient.mk _ x₀) :=
      (congrArg (pushUT D.ι₁) hq₁_proj).trans (hinv₁_apply _)
    let q₁s : Q₁.toCover.Total :=
      open Classical in if glueInl D Q₁ Q₂ φ q₁ = Quotient.mk _ x₀ then q₁ else Q₁.toCover.deck q₁
    have hq₁s_eq : glueInl D Q₁ Q₂ φ q₁s = Quotient.mk _ x₀ := by
      dsimp only [q₁s]; split_ifs with h
      · exact h
      · rcases glueFiber_two D Q₁ Q₂ φ (glueInl D Q₁ Q₂ φ q₁) (Quotient.mk _ x₀) hq₁_p with h' | h'
        · exact (h h'.symm).elim
        · exact h'.symm
    have hq₁s_bdy : (Q₁.toCover.proj q₁s).proj ∈ Set.range D.c₁.bdy := by
      have h1 : Q₁.toCover.proj q₁s = inv₁ ⟨glueProj D Q₁ Q₂ φ (Quotient.mk _ x₀), h1_mem⟩ :=
        injective_pushUT_ι₁ D ((congrArg (glueProj D Q₁ Q₂ φ) hq₁s_eq).trans
          (hinv₁_apply ⟨glueProj D Q₁ Q₂ φ (Quotient.mk _ x₀), h1_mem⟩).symm)
      rw [h1]; exact h1_bdy
    let q₂s : Q₂.toCover.Total := (seamMatch D Q₁ Q₂ φ ⟨q₁s, hq₁s_bdy⟩).1
    have hq₂s_eq : glueInr D Q₁ Q₂ φ q₂s = Quotient.mk _ x₀ :=
      (Quotient.sound ⟨hq₁s_bdy, rfl⟩ : glueInl D Q₁ Q₂ φ q₁s = glueInr D Q₁ Q₂ φ q₂s).symm.trans hq₁s_eq
    obtain ⟨V₁, U₁, s₁, hV₁o, hq₁V₁, hU₁o, hq₁U₁, _, _, hU₁, hV₁, hs₁⟩ := Q₁.toCover.evenlyCoveredAt q₁s
    obtain ⟨V₂, U₂, s₂, hV₂o, hq₂V₂, hU₂o, hq₂U₂, _, _, hU₂, hV₂, hs₂⟩ := Q₂.toCover.evenlyCoveredAt q₂s
    obtain ⟨O₁, hO₁o, hO₁_pre⟩ := hce₁.isInducing.isOpen_iff.mp hU₁o
    obtain ⟨O₂, hO₂o, hO₂_pre⟩ := hce₂.isInducing.isOpen_iff.mp hU₂o
    let SeamW₁ := {z : UnitTangentBundle2 W₁ // z.proj ∈ Set.range D.c₁.bdy}
    have hSeamW₁_closed : IsClosed {z : UnitTangentBundle2 W₁ | z.proj ∈ Set.range D.c₁.bdy} :=
      D.hclosed₁.preimage UnitTangentBundle2.continuous_baseProj
    have hce_seam : Topology.IsClosedEmbedding (fun z : SeamW₁ ↦ pushUT D.ι₁ z.1) :=
      hce₁.comp hSeamW₁_closed.isClosedEmbedding_subtypeVal
    let U_match : Set SeamW₁ := {z | z.1 ∈ U₁ ∧ ∀ hz : z.1 ∈ U₁,
      (seamMatch D Q₁ Q₂ φ ⟨s₁ z.1, by rw [(hU₁ z.1 hz).2]; exact z.2⟩).1 ∈ V₂}
    have hU_match_open : IsOpen U_match := by
      let U1S : Set SeamW₁ := Subtype.val ⁻¹' U₁
      have hU1So : IsOpen U1S := hU₁o.preimage continuous_subtype_val
      let f_match : U1S → Q₂.toCover.Total := fun z ↦
        (seamMatch D Q₁ Q₂ φ ⟨s₁ z.1.1, by rw [(hU₁ z.1.1 z.2).2]; exact z.1.2⟩).1
      have hf_cont : Continuous f_match :=
        (continuous_subtype_val.comp (continuous_seamMatch D Q₁ Q₂ φ)).comp
          (Continuous.subtype_mk ((continuousOn_iff_continuous_domRestrict.mp hs₁.continuousOn).comp
            (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) fun z ↦ z.2)) _)
      have heq : U_match = Subtype.val '' (f_match ⁻¹' V₂) := by
        ext z; constructor
        · rintro ⟨hz1, hz2⟩; exact ⟨⟨z, hz1⟩, hz2 hz1, rfl⟩
        · rintro ⟨⟨z', hz1⟩, hz2, rfl⟩; exact ⟨hz1, fun _ ↦ hz2⟩
      rw [heq]; exact hU1So.isOpenMap_subtype_val _ (hV₂o.preimage hf_cont)
    obtain ⟨O₃, hO₃o, hO₃_pre⟩ := hce_seam.isInducing.isOpen_iff.mp hU_match_open
    let O : Set (UnitTangentBundle2 D.GluedManifold) := O₁ ∩ O₂ ∩ O₃
    have hOo : IsOpen O := (hO₁o.inter hO₂o).inter hO₃o
    have hz_in_O : glueProj D Q₁ Q₂ φ (Quotient.mk _ x₀) ∈ O := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← hq₁s_eq]; change pushUT D.ι₁ (Q₁.toCover.proj q₁s) ∈ O₁
        rw [← mem_preimage, hO₁_pre]; exact hq₁U₁
      · rw [← hq₂s_eq]; change pushUT D.ι₂ (Q₂.toCover.proj q₂s) ∈ O₂
        rw [← mem_preimage, hO₂_pre]; exact hq₂U₂
      · rw [← hq₁s_eq]; change (⟨Q₁.toCover.proj q₁s, hq₁s_bdy⟩ : SeamW₁) ∈ (fun z : SeamW₁ ↦ pushUT D.ι₁ z.1) ⁻¹' O₃
        rw [hO₃_pre]; refine ⟨hq₁U₁, fun _ ↦ ?_⟩
        have hs1q : s₁ (Q₁.toCover.proj q₁s) = q₁s := hV₁ q₁s hq₁V₁
        have hsub : (⟨s₁ (Q₁.toCover.proj q₁s), by rw [(hU₁ _ hq₁U₁).2]; exact hq₁s_bdy⟩ : Q₁Seam D Q₁) =
            ⟨q₁s, hq₁s_bdy⟩ := Subtype.ext hs1q
        rw [hsub]; exact hq₂V₂
    have hO_match : ∀ (z : UnitTangentBundle2 D.GluedManifold) (hzO : z ∈ O) (h1 : z ∈ A₁) (h2 : z ∈ A₂),
        glueInl D Q₁ Q₂ φ (s₁ (inv₁ ⟨z, h1⟩)) = glueInr D Q₁ Q₂ φ (s₂ (inv₂ ⟨z, h2⟩)) := fun z hzO h1 h2 ↦ by
      have hzU₁ : inv₁ ⟨z, h1⟩ ∈ U₁ := by
        rw [← hO₁_pre]; change pushUT D.ι₁ (inv₁ ⟨z, h1⟩) ∈ O₁; rw [hinv₁_apply]; exact hzO.1.1
      have hzU₂ : inv₂ ⟨z, h2⟩ ∈ U₂ := by
        rw [← hO₂_pre]; change pushUT D.ι₂ (inv₂ ⟨z, h2⟩) ∈ O₂; rw [hinv₂_apply]; exact hzO.1.2
      have h1_bdy' : (inv₁ ⟨z, h1⟩).proj ∈ Set.range D.c₁.bdy := by
        rcases (hA₁₂_eq z).mp ⟨h1, h2⟩ with ⟨_, hb⟩; exact hb
      have hz_um : (⟨inv₁ ⟨z, h1⟩, h1_bdy'⟩ : SeamW₁) ∈ U_match := by
        rw [← hO₃_pre]; change pushUT D.ι₁ (inv₁ ⟨z, h1⟩) ∈ O₃; rw [hinv₁_apply]; exact hzO.2
      have hs1_bdy : (Q₁.toCover.proj (s₁ (inv₁ ⟨z, h1⟩))).proj ∈ Set.range D.c₁.bdy := by
        rw [(hU₁ _ hzU₁).2]; exact h1_bdy'
      have hmV₂ : (seamMatch D Q₁ Q₂ φ ⟨s₁ (inv₁ ⟨z, h1⟩), hs1_bdy⟩).1 ∈ V₂ := hz_um.2 hzU₁
      have hm_proj : Q₂.toCover.proj (seamMatch D Q₁ Q₂ φ ⟨s₁ (inv₁ ⟨z, h1⟩), hs1_bdy⟩).1 = inv₂ ⟨z, h2⟩ :=
        injective_pushUT_ι₂ D ((seamMatch_proj D Q₁ Q₂ φ _).trans
          ((congrArg (pushUT D.ι₁) (hU₁ _ hzU₁).2).trans ((hinv₁_apply ⟨z, h1⟩).trans (hinv₂_apply ⟨z, h2⟩).symm)))
      exact Quotient.sound ⟨hs1_bdy, (hV₂ _ hmV₂).symm.trans (congrArg s₂ hm_proj)⟩
    let sec : UnitTangentBundle2 D.GluedManifold → glueTotal D Q₁ Q₂ φ := fun z ↦
      open Classical in
      if h1 : z ∈ A₁ then glueInl D Q₁ Q₂ φ (s₁ (inv₁ ⟨z, h1⟩))
      else if h2 : z ∈ A₂ then glueInr D Q₁ Q₂ φ (s₂ (inv₂ ⟨z, h2⟩))
      else Quotient.mk _ x₀
    have hsec_eq1 : ∀ (z : UnitTangentBundle2 D.GluedManifold) (h1 : z ∈ A₁),
        sec z = glueInl D Q₁ Q₂ φ (s₁ (inv₁ ⟨z, h1⟩)) := fun z h1 ↦ by dsimp only [sec]; rw [dif_pos h1]
    have hsec_eq2 : ∀ (z : UnitTangentBundle2 D.GluedManifold) (_ : z ∈ O) (h2 : z ∈ A₂),
        sec z = glueInr D Q₁ Q₂ φ (s₂ (inv₂ ⟨z, h2⟩)) := fun z hzO h2 ↦ by
      dsimp only [sec]
      by_cases h1 : z ∈ A₁
      · rw [dif_pos h1]; exact hO_match z hzO h1 h2
      · rw [dif_neg h1, dif_pos h2]
    have hsec_cont : ContinuousOn sec O := by
      rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
      intro K hK
      let S₁ : Set O := {z : O | z.1 ∈ A₁}
      let S₂ : Set O := {z : O | z.1 ∈ A₂}
      have hS₁c : IsClosed S₁ := hA₁c.preimage continuous_subtype_val
      have hS₂c : IsClosed S₂ := hA₂c.preimage continuous_subtype_val
      have hcov : S₁ ∪ S₂ = univ := eq_univ_of_forall fun z ↦ by
        have h12 : z.1 ∈ A₁ ∨ z.1 ∈ A₂ := by rw [← mem_union, range_pushUT_union]; trivial
        exact h12
      have h1_cont : Continuous (fun z : S₁ ↦ O.domRestrict sec z.1) := by
        have hg : Continuous (fun z : S₁ ↦ glueInl D Q₁ Q₂ φ (s₁ (inv₁ ⟨z.1.1, z.2⟩))) :=
          (continuous_quotient_mk'.comp continuous_inl).comp
            ((continuousOn_iff_continuous_domRestrict.mp hs₁.continuousOn).comp
              (Continuous.subtype_mk (hinv₁_cont.comp (Continuous.subtype_mk
                (continuous_subtype_val.comp continuous_subtype_val) fun z ↦ z.2))
                fun z ↦ by rw [← hO₁_pre]; change pushUT D.ι₁ (inv₁ ⟨z.1.1, z.2⟩) ∈ O₁; rw [hinv₁_apply]; exact z.1.2.1.1))
        exact hg.congr fun z ↦ (hsec_eq1 z.1.1 z.2).symm
      have h2_cont : Continuous (fun z : S₂ ↦ O.domRestrict sec z.1) := by
        have hg : Continuous (fun z : S₂ ↦ glueInr D Q₁ Q₂ φ (s₂ (inv₂ ⟨z.1.1, z.2⟩))) :=
          (continuous_quotient_mk'.comp continuous_inr).comp
            ((continuousOn_iff_continuous_domRestrict.mp hs₂.continuousOn).comp
              (Continuous.subtype_mk (hinv₂_cont.comp (Continuous.subtype_mk
                (continuous_subtype_val.comp continuous_subtype_val) fun z ↦ z.2))
                fun z ↦ by rw [← hO₂_pre]; change pushUT D.ι₂ (inv₂ ⟨z.1.1, z.2⟩) ∈ O₂; rw [hinv₂_apply]; exact z.1.2.1.2))
        exact hg.congr fun z ↦ (hsec_eq2 z.1.1 z.1.2 z.2).symm
      have hK1 : IsClosed (O.domRestrict sec ⁻¹' K ∩ S₁) := by
        have hcl : IsClosed ((fun z : S₁ ↦ O.domRestrict sec z.1) ⁻¹' K) := hK.preimage h1_cont
        have heq : O.domRestrict sec ⁻¹' K ∩ S₁ = Subtype.val '' ((fun z : S₁ ↦ O.domRestrict sec z.1) ⁻¹' K) := by
          ext z; exact ⟨fun ⟨hk, h1⟩ ↦ ⟨⟨z, h1⟩, hk, rfl⟩, fun ⟨⟨z', h1⟩, hk, hEq⟩ ↦ hEq ▸ ⟨hk, h1⟩⟩
        rw [heq]; exact hS₁c.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hcl
      have hK2 : IsClosed (O.domRestrict sec ⁻¹' K ∩ S₂) := by
        have hcl : IsClosed ((fun z : S₂ ↦ O.domRestrict sec z.1) ⁻¹' K) := hK.preimage h2_cont
        have heq : O.domRestrict sec ⁻¹' K ∩ S₂ = Subtype.val '' ((fun z : S₂ ↦ O.domRestrict sec z.1) ⁻¹' K) := by
          ext z; exact ⟨fun ⟨hk, h2⟩ ↦ ⟨⟨z, h2⟩, hk, rfl⟩, fun ⟨⟨z', h2⟩, hk, hEq⟩ ↦ hEq ▸ ⟨hk, h2⟩⟩
        rw [heq]; exact hS₂c.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hcl
      have hun : O.domRestrict sec ⁻¹' K = (O.domRestrict sec ⁻¹' K ∩ S₁) ∪ (O.domRestrict sec ⁻¹' K ∩ S₂) := by
        rw [← inter_union_distrib_left, hcov, inter_univ]
      rw [hun]; exact hK1.union hK2
    have hright : ∀ z ∈ O, glueProj D Q₁ Q₂ φ (sec z) = z := fun z hzO ↦ by
      have hz12 : z ∈ A₁ ∨ z ∈ A₂ := by rw [← mem_union, range_pushUT_union]; trivial
      rcases hz12 with h1 | h2
      · rw [hsec_eq1 z h1]; change pushUT D.ι₁ (Q₁.toCover.proj (s₁ (inv₁ ⟨z, h1⟩))) = z
        have hzU₁ : inv₁ ⟨z, h1⟩ ∈ U₁ := by rw [← hO₁_pre]; change pushUT D.ι₁ _ ∈ O₁; rw [hinv₁_apply]; exact hzO.1.1
        rw [(hU₁ _ hzU₁).2, hinv₁_apply]
      · rw [hsec_eq2 z hzO h2]; change pushUT D.ι₂ (Q₂.toCover.proj (s₂ (inv₂ ⟨z, h2⟩))) = z
        have hzU₂ : inv₂ ⟨z, h2⟩ ∈ U₂ := by rw [← hO₂_pre]; change pushUT D.ι₂ _ ∈ O₂; rw [hinv₂_apply]; exact hzO.1.2
        rw [(hU₂ _ hzU₂).2, hinv₂_apply]
    let V : Set (glueTotal D Q₁ Q₂ φ) := sec '' O
    have hV_inl : glueInl D Q₁ Q₂ φ ⁻¹' V = (pushUT D.ι₁ ∘ Q₁.toCover.proj) ⁻¹' O ∩ V₁ := by
      ext q₁; constructor
      · rintro ⟨z, hzO, hsec⟩
        have h1 : z ∈ A₁ := by rw [← hright z hzO, hsec]; exact hmem₁ _
        rw [hsec_eq1 z h1] at hsec
        have hq1_eq := glueInl_injective D Q₁ Q₂ φ hsec
        have hzU₁ : inv₁ ⟨z, h1⟩ ∈ U₁ := by rw [← hO₁_pre]; change pushUT D.ι₁ _ ∈ O₁; rw [hinv₁_apply]; exact hzO.1.1
        refine ⟨?_, hq1_eq ▸ (hU₁ _ hzU₁).1⟩
        change pushUT D.ι₁ (Q₁.toCover.proj q₁) ∈ O
        rw [← hq1_eq, (hU₁ _ hzU₁).2, hinv₁_apply]; exact hzO
      · rintro ⟨hqO, hqV₁⟩
        refine ⟨pushUT D.ι₁ (Q₁.toCover.proj q₁), hqO, ?_⟩
        rw [hsec_eq1 _ (hmem₁ _), hinv₁_left (Q₁.toCover.proj q₁) (hmem₁ _), hV₁ q₁ hqV₁]
    have hV_inr : glueInr D Q₁ Q₂ φ ⁻¹' V = (pushUT D.ι₂ ∘ Q₂.toCover.proj) ⁻¹' O ∩ V₂ := by
      ext q₂; constructor
      · rintro ⟨z, hzO, hsec⟩
        have h2 : z ∈ A₂ := by rw [← hright z hzO, hsec]; exact hmem₂ _
        rw [hsec_eq2 z hzO h2] at hsec
        have hq2_eq := glueInr_injective D Q₁ Q₂ φ hsec
        have hzU₂ : inv₂ ⟨z, h2⟩ ∈ U₂ := by rw [← hO₂_pre]; change pushUT D.ι₂ _ ∈ O₂; rw [hinv₂_apply]; exact hzO.1.2
        refine ⟨?_, hq2_eq ▸ (hU₂ _ hzU₂).1⟩
        change pushUT D.ι₂ (Q₂.toCover.proj q₂) ∈ O
        rw [← hq2_eq, (hU₂ _ hzU₂).2, hinv₂_apply]; exact hzO
      · rintro ⟨hqO, hqV₂⟩
        refine ⟨pushUT D.ι₂ (Q₂.toCover.proj q₂), hqO, ?_⟩
        rw [hsec_eq2 (pushUT D.ι₂ (Q₂.toCover.proj q₂)) hqO (hmem₂ _),
          hinv₂_left (Q₂.toCover.proj q₂) (hmem₂ _), hV₂ q₂ hqV₂]
    have hVo : IsOpen V := (isOpen_glueTotal_iff D Q₁ Q₂ φ V).mpr (by
      rw [hV_inl, hV_inr]
      exact ⟨(hOo.preimage ((continuous_pushUT_ι₁ D).comp Q₁.toCover.continuous_proj)).inter hV₁o,
       (hOo.preimage ((continuous_pushUT_ι₂ D).comp Q₂.toCover.continuous_proj)).inter hV₂o⟩)
    refine ⟨{
      toFun := glueProj D Q₁ Q₂ φ, invFun := sec, source := V, target := O
      map_source' := by rintro _ ⟨z, hzO, rfl⟩; rw [hright z hzO]; exact hzO
      map_target' := fun z hzO ↦ ⟨z, hzO, rfl⟩
      left_inv' := by rintro _ ⟨z, hzO, rfl⟩; rw [hright z hzO]
      right_inv' := hright
      open_source := hVo, open_target := hOo
      continuousOn_toFun := (continuous_glueProj D Q₁ Q₂ φ).continuousOn
      continuousOn_invFun := hsec_cont },
      by change Quotient.mk (glueSetoid D Q₁ Q₂ φ) x₀ ∈ V
         rw [← hq₁s_eq]; change q₁s ∈ glueInl D Q₁ Q₂ φ ⁻¹' V; rw [hV_inl]
         exact ⟨by change pushUT D.ι₁ (Q₁.toCover.proj q₁s) ∈ O
                   change glueProj D Q₁ Q₂ φ (glueInl D Q₁ Q₂ φ q₁s) ∈ O
                   rwa [hq₁s_eq], hq₁V₁⟩, fun _ _ ↦ rfl⟩
  · -- Non-seam case: `x₀ = inl q₁` (outside `A₂`) or `x₀ = inr q₂` (outside `A₁`)
    rcases x₀ with q₁ | q₂
    · obtain ⟨V₁, U₁, s₁, hV₁o, hq₁V₁, hU₁o, hq₁U₁, _, _, hU₁, hV₁, hs₁⟩ := Q₁.toCover.evenlyCoveredAt q₁
      obtain ⟨O₁, hO₁o, hO₁_pre⟩ := hce₁.isInducing.isOpen_iff.mp hU₁o
      let O : Set (UnitTangentBundle2 D.GluedManifold) := O₁ ∩ A₂ᶜ
      have hOo : IsOpen O := hO₁o.inter hA₂c.isOpen_compl
      have hO_sub : O ⊆ A₁ := fun z hz ↦ by
        have h12 : z ∈ A₁ ∨ z ∈ A₂ := by rw [← mem_union, range_pushUT_union]; trivial
        exact h12.resolve_right hz.2
      let sec : UnitTangentBundle2 D.GluedManifold → glueTotal D Q₁ Q₂ φ := fun z ↦
        open Classical in if h1 : z ∈ A₁ then glueInl D Q₁ Q₂ φ (s₁ (inv₁ ⟨z, h1⟩)) else glueInl D Q₁ Q₂ φ q₁
      have hsec_eq : ∀ (z : UnitTangentBundle2 D.GluedManifold) (h1 : z ∈ A₁),
          sec z = glueInl D Q₁ Q₂ φ (s₁ (inv₁ ⟨z, h1⟩)) := fun z h1 ↦ by dsimp only [sec]; rw [dif_pos h1]
      have hsec_cont : ContinuousOn sec O := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hg : Continuous (fun z : O ↦ glueInl D Q₁ Q₂ φ (s₁ (inv₁ ⟨z.1, hO_sub z.2⟩))) :=
          (continuous_quotient_mk'.comp continuous_inl).comp
            ((continuousOn_iff_continuous_domRestrict.mp hs₁.continuousOn).comp
              (Continuous.subtype_mk (hinv₁_cont.comp (Continuous.subtype_mk continuous_subtype_val fun z ↦ hO_sub z.2))
                fun z ↦ by rw [← hO₁_pre]; change pushUT D.ι₁ (inv₁ ⟨z.1, hO_sub z.2⟩) ∈ O₁; rw [hinv₁_apply]; exact z.2.1))
        exact hg.congr fun z ↦ (hsec_eq z.1 (hO_sub z.2)).symm
      let V : Set (glueTotal D Q₁ Q₂ φ) := sec '' O
      have hright : ∀ z ∈ O, glueProj D Q₁ Q₂ φ (sec z) = z := fun z hzO ↦ by
        rw [hsec_eq z (hO_sub hzO)]; change pushUT D.ι₁ (Q₁.toCover.proj (s₁ (inv₁ ⟨z, hO_sub hzO⟩))) = z
        have hzU₁ : inv₁ ⟨z, hO_sub hzO⟩ ∈ U₁ := by rw [← hO₁_pre]; change pushUT D.ι₁ _ ∈ O₁; rw [hinv₁_apply]; exact hzO.1
        rw [(hU₁ _ hzU₁).2, hinv₁_apply]
      have hVo : IsOpen V := (isOpen_glueTotal_iff D Q₁ Q₂ φ V).mpr ⟨by
        have heq : glueInl D Q₁ Q₂ φ ⁻¹' V = (pushUT D.ι₁ ∘ Q₁.toCover.proj) ⁻¹' O ∩ V₁ := by
          ext a; constructor
          · rintro ⟨z, hzO, hsec⟩
            rw [hsec_eq z (hO_sub hzO)] at hsec; have ha := glueInl_injective D Q₁ Q₂ φ hsec
            have hzU₁ : inv₁ ⟨z, hO_sub hzO⟩ ∈ U₁ := by rw [← hO₁_pre]; change pushUT D.ι₁ _ ∈ O₁; rw [hinv₁_apply]; exact hzO.1
            exact ⟨by change pushUT D.ι₁ (Q₁.toCover.proj a) ∈ O; rw [← ha, (hU₁ _ hzU₁).2, hinv₁_apply]; exact hzO,
              ha ▸ (hU₁ _ hzU₁).1⟩
          · rintro ⟨haO, haV₁⟩
            exact ⟨pushUT D.ι₁ (Q₁.toCover.proj a), haO, by
              rw [hsec_eq _ (hmem₁ _), hinv₁_left (Q₁.toCover.proj a) (hmem₁ _), hV₁ a haV₁]⟩
        rw [heq]; exact (hOo.preimage ((continuous_pushUT_ι₁ D).comp Q₁.toCover.continuous_proj)).inter hV₁o, by
        have heq : glueInr D Q₁ Q₂ φ ⁻¹' V = ∅ := by
          ext b; simp only [mem_preimage, mem_empty_iff_false, iff_false]
          rintro ⟨z, hzO, hsec⟩
          have hz_eq := hright z hzO; rw [hsec] at hz_eq
          exact hzO.2 ⟨Q₂.toCover.proj b, hz_eq⟩
        rw [heq]; exact isOpen_empty⟩
      refine ⟨{
        toFun := glueProj D Q₁ Q₂ φ, invFun := sec, source := V, target := O
        map_source' := by rintro _ ⟨z, hzO, rfl⟩; rw [hright z hzO]; exact hzO
        map_target' := fun z hzO ↦ ⟨z, hzO, rfl⟩
        left_inv' := by rintro _ ⟨z, hzO, rfl⟩; rw [hright z hzO]
        right_inv' := hright, open_source := hVo, open_target := hOo
        continuousOn_toFun := (continuous_glueProj D Q₁ Q₂ φ).continuousOn, continuousOn_invFun := hsec_cont },
        ⟨pushUT D.ι₁ (Q₁.toCover.proj q₁), ⟨by rw [← mem_preimage, hO₁_pre]; exact hq₁U₁,
          fun h2 ↦ hseam ⟨hmem₁ _, h2⟩⟩,
          by rw [hsec_eq _ (hmem₁ _), hinv₁_left (Q₁.toCover.proj q₁) (hmem₁ _), hV₁ q₁ hq₁V₁]; rfl⟩, fun _ _ ↦ rfl⟩
    · obtain ⟨V₂, U₂, s₂, hV₂o, hq₂V₂, hU₂o, hq₂U₂, _, _, hU₂, hV₂, hs₂⟩ := Q₂.toCover.evenlyCoveredAt q₂
      obtain ⟨O₂, hO₂o, hO₂_pre⟩ := hce₂.isInducing.isOpen_iff.mp hU₂o
      let O : Set (UnitTangentBundle2 D.GluedManifold) := O₂ ∩ A₁ᶜ
      have hOo : IsOpen O := hO₂o.inter hA₁c.isOpen_compl
      have hO_sub : O ⊆ A₂ := fun z hz ↦ by
        have h12 : z ∈ A₁ ∨ z ∈ A₂ := by rw [← mem_union, range_pushUT_union]; trivial
        exact h12.resolve_left hz.2
      let sec : UnitTangentBundle2 D.GluedManifold → glueTotal D Q₁ Q₂ φ := fun z ↦
        open Classical in if h2 : z ∈ A₂ then glueInr D Q₁ Q₂ φ (s₂ (inv₂ ⟨z, h2⟩)) else glueInr D Q₁ Q₂ φ q₂
      have hsec_eq : ∀ (z : UnitTangentBundle2 D.GluedManifold) (h2 : z ∈ A₂),
          sec z = glueInr D Q₁ Q₂ φ (s₂ (inv₂ ⟨z, h2⟩)) := fun z h2 ↦ by dsimp only [sec]; rw [dif_pos h2]
      have hsec_cont : ContinuousOn sec O := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hg : Continuous (fun z : O ↦ glueInr D Q₁ Q₂ φ (s₂ (inv₂ ⟨z.1, hO_sub z.2⟩))) :=
          (continuous_quotient_mk'.comp continuous_inr).comp
            ((continuousOn_iff_continuous_domRestrict.mp hs₂.continuousOn).comp
              (Continuous.subtype_mk (hinv₂_cont.comp (Continuous.subtype_mk continuous_subtype_val fun z ↦ hO_sub z.2))
                fun z ↦ by rw [← hO₂_pre]; change pushUT D.ι₂ (inv₂ ⟨z.1, hO_sub z.2⟩) ∈ O₂; rw [hinv₂_apply]; exact z.2.1))
        exact hg.congr fun z ↦ (hsec_eq z.1 (hO_sub z.2)).symm
      let V : Set (glueTotal D Q₁ Q₂ φ) := sec '' O
      have hright : ∀ z ∈ O, glueProj D Q₁ Q₂ φ (sec z) = z := fun z hzO ↦ by
        rw [hsec_eq z (hO_sub hzO)]; change pushUT D.ι₂ (Q₂.toCover.proj (s₂ (inv₂ ⟨z, hO_sub hzO⟩))) = z
        have hzU₂ : inv₂ ⟨z, hO_sub hzO⟩ ∈ U₂ := by rw [← hO₂_pre]; change pushUT D.ι₂ _ ∈ O₂; rw [hinv₂_apply]; exact hzO.1
        rw [(hU₂ _ hzU₂).2, hinv₂_apply]
      have hVo : IsOpen V := (isOpen_glueTotal_iff D Q₁ Q₂ φ V).mpr ⟨by
        have heq : glueInl D Q₁ Q₂ φ ⁻¹' V = ∅ := by
          ext a; simp only [mem_preimage, mem_empty_iff_false, iff_false]
          rintro ⟨z, hzO, hsec⟩
          have hz_eq := hright z hzO; rw [hsec] at hz_eq
          exact hzO.2 ⟨Q₁.toCover.proj a, hz_eq⟩
        rw [heq]; exact isOpen_empty, by
        have heq : glueInr D Q₁ Q₂ φ ⁻¹' V = (pushUT D.ι₂ ∘ Q₂.toCover.proj) ⁻¹' O ∩ V₂ := by
          ext b; constructor
          · rintro ⟨z, hzO, hsec⟩
            rw [hsec_eq z (hO_sub hzO)] at hsec; have hb := glueInr_injective D Q₁ Q₂ φ hsec
            have hzU₂ : inv₂ ⟨z, hO_sub hzO⟩ ∈ U₂ := by rw [← hO₂_pre]; change pushUT D.ι₂ _ ∈ O₂; rw [hinv₂_apply]; exact hzO.1
            exact ⟨by change pushUT D.ι₂ (Q₂.toCover.proj b) ∈ O; rw [← hb, (hU₂ _ hzU₂).2, hinv₂_apply]; exact hzO,
              hb ▸ (hU₂ _ hzU₂).1⟩
          · rintro ⟨hbO, hbV₂⟩
            exact ⟨pushUT D.ι₂ (Q₂.toCover.proj b), hbO, by
              rw [hsec_eq _ (hmem₂ _), hinv₂_left (Q₂.toCover.proj b) (hmem₂ _), hV₂ b hbV₂]⟩
        rw [heq]; exact (hOo.preimage ((continuous_pushUT_ι₂ D).comp Q₂.toCover.continuous_proj)).inter hV₂o⟩
      refine ⟨{
        toFun := glueProj D Q₁ Q₂ φ, invFun := sec, source := V, target := O
        map_source' := by rintro _ ⟨z, hzO, rfl⟩; rw [hright z hzO]; exact hzO
        map_target' := fun z hzO ↦ ⟨z, hzO, rfl⟩
        left_inv' := by rintro _ ⟨z, hzO, rfl⟩; rw [hright z hzO]
        right_inv' := hright, open_source := hVo, open_target := hOo
        continuousOn_toFun := (continuous_glueProj D Q₁ Q₂ φ).continuousOn, continuousOn_invFun := hsec_cont },
        ⟨pushUT D.ι₂ (Q₂.toCover.proj q₂), ⟨by rw [← mem_preimage, hO₂_pre]; exact hq₂U₂,
          fun h1 ↦ hseam ⟨h1, hmem₂ _⟩⟩,
          by rw [hsec_eq _ (hmem₂ _), hinv₂_left (Q₂.toCover.proj q₂) (hmem₂ _), hV₂ q₂ hq₂V₂]; rfl⟩, fun _ _ ↦ rfl⟩

private def glueCover : SmoothDoubleCover.{u} I_UT (UnitTangentBundle2 D.GluedManifold) :=
  SmoothDoubleCover.ofTopDoubleCover I_UT (glueTotal D Q₁ Q₂ φ)
    (glueProj D Q₁ Q₂ φ) (glueDeck D Q₁ Q₂ φ)
    (continuous_glueProj D Q₁ Q₂ φ) (continuous_glueDeck D Q₁ Q₂ φ)
    (glueDeck_deck D Q₁ Q₂ φ) (glueDeck_ne D Q₁ Q₂ φ) (glueProj_deck D Q₁ Q₂ φ)
    (glueProj_surjective D Q₁ Q₂ φ) (glueFiber_two D Q₁ Q₂ φ) (glueProj_local_homeo D Q₁ Q₂ φ)

/-- Collar gluing of two 2-dimensional spin structures along a matching boundary isomorphism. -/
def glue : SpinStructure2.{u} D.GluedManifold where
  toCover := glueCover D Q₁ Q₂ φ
  fiber_connected w := by
    induction w using Quotient.inductionOn' with | h x =>
    rcases x with w₁ | w₂
    · have heq : (glueProj D Q₁ Q₂ φ) ⁻¹' {z : UnitTangentBundle2 D.GluedManifold | z.proj = D.ι₁ w₁} =
          glueInl D Q₁ Q₂ φ '' (Q₁.toCover.proj ⁻¹' {z : UnitTangentBundle2 W₁ | z.proj = w₁}) := by
        ext q; constructor
        · intro hq
          have hmem : glueProj D Q₁ Q₂ φ q ∈ Set.range (pushUT D.ι₁) := by rw [range_pushUT_ι₁]; exact ⟨w₁, hq.symm⟩
          rcases hmem with ⟨z₁, hz₁⟩
          obtain ⟨q₁, hq₁⟩ := Q₁.toCover.proj_surjective z₁
          have hq1_w : (Q₁.toCover.proj q₁).proj = w₁ :=
            D.ι₁_injective ((congrArg Bundle.TotalSpace.proj (hq₁.symm ▸ hz₁)).trans hq)
          rcases glueFiber_two D Q₁ Q₂ φ (glueInl D Q₁ Q₂ φ q₁) q ((congrArg (pushUT D.ι₁) hq₁).trans hz₁) with rfl | rfl
          · exact ⟨q₁, hq1_w, rfl⟩
          · exact ⟨Q₁.toCover.deck q₁, by change (Q₁.toCover.proj (Q₁.toCover.deck q₁)).proj = w₁; rw [Q₁.toCover.proj_deck]; exact hq1_w, rfl⟩
        · rintro ⟨q₁, hq₁, rfl⟩; change D.ι₁ (Q₁.toCover.proj q₁).proj = D.ι₁ w₁; rw [hq₁]
      exact heq ▸ (Q₁.fiber_connected w₁).image (glueInl D Q₁ Q₂ φ) (continuous_quotient_mk'.comp continuous_inl).continuousOn
    · have heq : (glueProj D Q₁ Q₂ φ) ⁻¹' {z : UnitTangentBundle2 D.GluedManifold | z.proj = D.ι₂ w₂} =
          glueInr D Q₁ Q₂ φ '' (Q₂.toCover.proj ⁻¹' {z : UnitTangentBundle2 W₂ | z.proj = w₂}) := by
        ext q; constructor
        · intro hq
          have hmem : glueProj D Q₁ Q₂ φ q ∈ Set.range (pushUT D.ι₂) := by rw [range_pushUT_ι₂]; exact ⟨w₂, hq.symm⟩
          rcases hmem with ⟨z₂, hz₂⟩
          obtain ⟨q₂, hq₂⟩ := Q₂.toCover.proj_surjective z₂
          have hq2_w : (Q₂.toCover.proj q₂).proj = w₂ :=
            D.ι₂_injective ((congrArg Bundle.TotalSpace.proj (hq₂.symm ▸ hz₂)).trans hq)
          rcases glueFiber_two D Q₁ Q₂ φ (glueInr D Q₁ Q₂ φ q₂) q ((congrArg (pushUT D.ι₂) hq₂).trans hz₂) with rfl | rfl
          · exact ⟨q₂, hq2_w, rfl⟩
          · exact ⟨Q₂.toCover.deck q₂, by change (Q₂.toCover.proj (Q₂.toCover.deck q₂)).proj = w₂; rw [Q₂.toCover.proj_deck]; exact hq2_w, rfl⟩
        · rintro ⟨q₂, hq₂, rfl⟩; change D.ι₂ (Q₂.toCover.proj q₂).proj = D.ι₂ w₂; rw [hq₂]
      exact heq ▸ (Q₂.fiber_connected w₂).image (glueInr D Q₁ Q₂ φ) (continuous_quotient_mk'.comp continuous_inr).continuousOn

private lemma glue_restrictLeft_map_eq {M₁ : Type u} [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₁] [IsManifold (𝓡 1) ∞ M₁]
    (cL : BoundaryCollar (𝓡 1) ∞ M₁ W₁) (hdisj : Disjoint cL.target (Set.range D.c₁.bdy))
    (p : (Q₁.restrictLeft cL).Total) :
    collarOutwardSection (D.pushCollarLeft cL hdisj) p.1.1 =
      (glue D Q₁ Q₂ φ).toCover.proj (glueInl D Q₁ Q₂ φ p.1.2) := by
  change collarOutwardSection (D.pushCollarLeft cL hdisj) p.1.1 = pushUT D.ι₁ (Q₁.toCover.proj p.1.2)
  rw [← p.2]
  exact collarNormalSection_postCompOpen D.openEmbedLeftDiffeo cL hdisj.subset_compl_right D.ι₁
    (fun _ ↦ rfl) (-1) p.1.1

/-- Left boundary restriction of `SpinStructure2.glue` along `D.pushCollarLeft cL hdisj`. -/
def glue_restrictLeft_iso {M₁ : Type u} [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₁] [IsManifold (𝓡 1) ∞ M₁]
    (cL : BoundaryCollar (𝓡 1) ∞ M₁ W₁) (hdisj : Disjoint cL.target (Set.range D.c₁.bdy)) :
    SpinStructure1Iso ((glue D Q₁ Q₂ φ).restrictLeft (D.pushCollarLeft cL hdisj)) (Q₁.restrictLeft cL) :=
  let f : (Q₁.restrictLeft cL).Total → ((glue D Q₁ Q₂ φ).restrictLeft (D.pushCollarLeft cL hdisj)).Total :=
    fun p ↦ ⟨(p.1.1, glueInl D Q₁ Q₂ φ p.1.2), glue_restrictLeft_map_eq D Q₁ Q₂ φ cL hdisj p⟩
  SmoothDoubleCover.isoSymm (SmoothDoubleCover.isoOfContinuousMap
    (P₁ := Q₁.restrictLeft cL) (P₂ := (glue D Q₁ Q₂ φ).restrictLeft (D.pushCollarLeft cL hdisj)) f
    (Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_quotient_mk'.comp continuous_inl).comp (continuous_snd.comp continuous_subtype_val))) _)
    (fun _ ↦ rfl) (fun _ ↦ rfl))

private lemma glue_restrictRight_map_eq {M₂ : Type u} [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₂] [IsManifold (𝓡 1) ∞ M₂]
    (cR : BoundaryCollar (𝓡 1) ∞ M₂ W₂) (hdisj : Disjoint cR.target (Set.range D.c₂.bdy))
    (p : (Q₂.restrictRight cR).Total) :
    collarInwardSection (D.pushCollarRight cR hdisj) p.1.1 =
      (glue D Q₁ Q₂ φ).toCover.proj (glueInr D Q₁ Q₂ φ p.1.2) := by
  change collarInwardSection (D.pushCollarRight cR hdisj) p.1.1 = pushUT D.ι₂ (Q₂.toCover.proj p.1.2)
  rw [← p.2]
  exact collarNormalSection_postCompOpen D.openEmbedRightDiffeo cR hdisj.subset_compl_right D.ι₂
    (fun _ ↦ rfl) 1 p.1.1

/-- Right boundary restriction of `SpinStructure2.glue` along `D.pushCollarRight cR hdisj`. -/
def glue_restrictRight_iso {M₂ : Type u} [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₂] [IsManifold (𝓡 1) ∞ M₂]
    (cR : BoundaryCollar (𝓡 1) ∞ M₂ W₂) (hdisj : Disjoint cR.target (Set.range D.c₂.bdy)) :
    SpinStructure1Iso ((glue D Q₁ Q₂ φ).restrictRight (D.pushCollarRight cR hdisj)) (Q₂.restrictRight cR) :=
  let f : (Q₂.restrictRight cR).Total → ((glue D Q₁ Q₂ φ).restrictRight (D.pushCollarRight cR hdisj)).Total :=
    fun p ↦ ⟨(p.1.1, glueInr D Q₁ Q₂ φ p.1.2), glue_restrictRight_map_eq D Q₁ Q₂ φ cR hdisj p⟩
  SmoothDoubleCover.isoSymm (SmoothDoubleCover.isoOfContinuousMap
    (P₁ := Q₂.restrictRight cR) (P₂ := (glue D Q₁ Q₂ φ).restrictRight (D.pushCollarRight cR hdisj)) f
    (Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_quotient_mk'.comp continuous_inr).comp (continuous_snd.comp continuous_subtype_val))) _)
    (fun _ ↦ rfl) (fun _ ↦ rfl))

end GlueCover

end SpinStructure2

end SymmetryPhysics.Topology.GeometricBordism
