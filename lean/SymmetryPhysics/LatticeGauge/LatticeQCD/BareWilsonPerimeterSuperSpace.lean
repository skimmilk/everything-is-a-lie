/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterPolymers

/-!
# Admissible Orbit-Atom Sets & Non-Crossing Super-Polymer Bijection

Constructs the non-crossing super-polymer space `SuperBox rp` for an `R × T` rectangle `rp`
in 4D `SU(N)` dynamical Wilson-fermion Lattice QCD:
- `AdmissibleAtoms rp A`: plaquette-hit on-loop links never coexist with singleton on-loop atoms.
- `SuperBox rp`, `superIncompat rp`, `superComponents rp`: crossing-merged orbit-atom super-polymers
  with exact bijection `sum_admissible_eq_superZ` and exact untouched equality
  `superBox_sdiff_eq_bulkBox_sdiff : SuperBox rp \ SuperTouchC rp = BulkBox L \ BulkTouchC rp`.
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Grassmann
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.FradkinShenkerSUN MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Admissible Atoms & Non-Crossing Super-Polymer Bijection -/

section SuperPolymerSpace
variable {L : Fin 4 → ℕ}

def rectLinkSet (rp : RectParams L) : Finset (Link4D L) := Finset.univ.image (rectLinkAt rp)
def rectVertSet (rp : RectParams L) : Finset (Site4D L) := Finset.univ.image (rectVertAt rp)
def onLoopAtom (rp : RectParams L) (k : Fin rp.perim) : OrbitAtom L := Sum.inr {rectLinkAt rp k}
def onLoopAtoms (rp : RectParams L) : Finset (OrbitAtom L) := Finset.univ.image (onLoopAtom rp)

lemma linkOrbit_rectLinkAt (rp : RectParams L) (k : Fin rp.perim) :
    linkOrbit (rectLinkAt rp k) = {rectLinkAt rp k} := by
  ext e; simp only [linkOrbit, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun ⟨g, hg⟩ => by rw [← hg, gActLink_rectLinkAt rp g k], fun he => ⟨(false, false), by rw [gActLink_rectLinkAt, he]⟩⟩

lemma onLoopAtom_mem_allOrbitAtoms (rp : RectParams L) (k : Fin rp.perim) :
    onLoopAtom rp k ∈ allOrbitAtoms L := by
  refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨{rectLinkAt rp k}, ?_, rfl⟩)
  rw [← linkOrbit_rectLinkAt rp k]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma onLoopAtom_injective (rp : RectParams L) : Function.Injective (onLoopAtom rp) := fun i j h => by
  have h1 : ({rectLinkAt rp i} : Finset (Link4D L)) = {rectLinkAt rp j} := Sum.inr.inj h
  exact rectLinkAt_injective rp (Finset.singleton_injective h1)

lemma mem_linkOrbit_rectLinkAt_iff (rp : RectParams L) {o : Finset (Link4D L)} (ho : o ∈ allLinkOrbits L)
    (k : Fin rp.perim) : rectLinkAt rp k ∈ o ↔ o = {rectLinkAt rp k} := by
  rcases Finset.mem_image.mp ho with ⟨e, _, rfl⟩
  exact ⟨fun h => by rw [← linkOrbit_eq_of_mem h, linkOrbit_rectLinkAt], fun h => by rw [h]; exact Finset.mem_singleton_self _⟩

lemma rectVertAt_mem_linkSites_rectLinkAt (rp : RectParams L) (k : Fin rp.perim) :
    rectVertAt rp k ∈ linkSites4D (rectLinkAt rp k) := by
  rcases rectLinkAt_geom rp k with ⟨ht, hf⟩
  cases hb : (rectOrientedLinkAt rp k).2
  · rw [← (hf hb).2.2.1]; simp [linkSites4D]
  · rw [← (ht hb).2.1]; simp [linkSites4D]

lemma rectVertAt_next_mem_linkSites_rectLinkAt (rp : RectParams L) (k : Fin rp.perim) :
    rectVertAt rp (rectNextIdx rp k) ∈ linkSites4D (rectLinkAt rp k) := by
  rcases rectLinkAt_geom rp k with ⟨ht, hf⟩
  cases hb : (rectOrientedLinkAt rp k).2
  · rw [← (hf hb).2.1]; simp [linkSites4D]
  · rw [← (ht hb).2.2.1]; simp [linkSites4D]

/-- Plaquette links carried by the plaquette-orbit atoms in `A`. -/
def plaqAtomLinks (A : Finset (OrbitAtom L)) : Finset (Link4D L) :=
  (A.filter fun a => a.isLeft = true).biUnion atomLinks

lemma plaqAtomLinks_subset_polymerLinks (A : Finset (OrbitAtom L)) :
    plaqAtomLinks A ⊆ polymerLinks A :=
  Finset.biUnion_subset_biUnion_of_subset_left atomLinks (Finset.filter_subset _ _)

lemma plaqAtomLinks_union (A B : Finset (OrbitAtom L)) :
    plaqAtomLinks (A ∪ B) = plaqAtomLinks A ∪ plaqAtomLinks B := by
  simp [plaqAtomLinks, Finset.filter_union, Finset.union_biUnion]

/-- An atom set `A` is admissible for `rp` if `A ⊆ allOrbitAtoms L` and no on-loop link atom
coexists with a plaquette orbit touching that same on-loop link. -/
def AdmissibleAtoms (rp : RectParams L) (A : Finset (OrbitAtom L)) : Prop :=
  A ⊆ allOrbitAtoms L ∧ ∀ k : Fin rp.perim, onLoopAtom rp k ∈ A → rectLinkAt rp k ∉ plaqAtomLinks A

instance instDecidablePredAdmissibleAtoms (rp : RectParams L) : DecidablePred (AdmissibleAtoms rp) :=
  fun _ => by unfold AdmissibleAtoms; infer_instance

lemma admissibleAtoms_subset {rp : RectParams L} {A B : Finset (OrbitAtom L)}
    (hAB : A ⊆ B) (hB : AdmissibleAtoms rp B) : AdmissibleAtoms rp A :=
  ⟨hAB.trans hB.1, fun k hk hpl => hB.2 k (hAB hk) (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset_filter _ hAB) hpl)⟩

lemma rectLinkAt_mem_polymerLinks_iff {rp : RectParams L} {A : Finset (OrbitAtom L)}
    (hA : A ⊆ allOrbitAtoms L) (k : Fin rp.perim) :
    rectLinkAt rp k ∈ polymerLinks A ↔ rectLinkAt rp k ∈ plaqAtomLinks A ∨ onLoopAtom rp k ∈ A := by
  constructor
  · intro h; rcases Finset.mem_biUnion.mp h with ⟨a, ha, he⟩
    cases a with
    | inl o_p => exact Or.inl (Finset.mem_biUnion.mpr ⟨Sum.inl o_p, Finset.mem_filter.mpr ⟨ha, rfl⟩, he⟩)
    | inr o_l =>
      have ho : o_l ∈ allLinkOrbits L := by
        rcases Finset.mem_union.mp (hA ha) with h1 | h2
        · rcases Finset.mem_map.mp h1 with ⟨_, _, h'⟩; cases h'
        · rcases Finset.mem_map.mp h2 with ⟨o', ho', h'⟩; exact Sum.inr.inj h' ▸ ho'
      have heq : o_l = {rectLinkAt rp k} := (mem_linkOrbit_rectLinkAt_iff rp ho k).mp he
      subst heq; exact Or.inr ha
  · rintro (h | h)
    · exact plaqAtomLinks_subset_polymerLinks A h
    · exact Finset.mem_biUnion.mpr ⟨onLoopAtom rp k, h, Finset.mem_singleton_self _⟩

lemma admissibleAtoms_iff_atomComponents {rp : RectParams L} {A : Finset (OrbitAtom L)}
    (hA : A ⊆ allOrbitAtoms L) :
    AdmissibleAtoms rp A ↔ ∀ γ ∈ atomComponents A, AdmissibleAtoms rp γ := by
  refine ⟨fun h γ hγ => admissibleAtoms_subset (by rw [← biUnion_atomComponents A]; exact Finset.subset_biUnion_of_mem id hγ) h,
    fun h => ⟨hA, fun k hk hpl => ?_⟩⟩
  rcases Finset.mem_biUnion.mp hpl with ⟨a, ha, he⟩
  have haA : a ∈ A := (Finset.mem_filter.mp ha).1
  have hadj : atomAdj (onLoopAtom rp k) a := Finset.not_disjoint_iff.mpr
    ⟨(rectLinkAt rp k).2.1,
      Finset.mem_biUnion.mpr ⟨rectLinkAt rp k, Finset.mem_singleton_self _, by simp [linkSites4D]⟩,
      Finset.mem_biUnion.mpr ⟨rectLinkAt rp k, he, by simp [linkSites4D]⟩⟩
  have hmem : a ∈ atomCompOf A (onLoopAtom rp k) := by
    classical exact Finset.mem_filter.mpr ⟨haA, Relation.ReflTransGen.single ⟨hk, haA, hadj⟩⟩
  have hself : onLoopAtom rp k ∈ atomCompOf A (onLoopAtom rp k) := by
    classical exact Finset.mem_filter.mpr ⟨hk, Relation.ReflTransGen.refl⟩
  have hcomp : atomCompOf A (onLoopAtom rp k) ∈ atomComponents A := Finset.mem_image_of_mem _ hk
  exact (h _ hcomp).2 k hself (Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨hmem, (Finset.mem_filter.mp ha).2⟩, he⟩)

/-- Boundary vertex indices touched by an atom cluster `S`. -/
def touchIdx (rp : RectParams L) (S : Finset (OrbitAtom L)) : Finset ℕ :=
  (Finset.range rp.perim).filter fun k => ∃ hk : k < rp.perim, rectVertAt rp ⟨k, hk⟩ ∈ polymerSites S

lemma touchIdx_biUnion {α : Type*} [DecidableEq α] (rp : RectParams L) (𝒞 : Finset α)
    (F : α → Finset (OrbitAtom L)) :
    touchIdx rp (𝒞.biUnion F) = 𝒞.biUnion (fun x => touchIdx rp (F x)) := by
  ext k; simp only [touchIdx, Finset.mem_filter, Finset.mem_biUnion, polymerSites]
  constructor
  · rintro ⟨hk, hlt, a, ⟨x, hx, hax⟩, hva⟩; exact ⟨x, hx, hk, hlt, a, hax, hva⟩
  · rintro ⟨x, hx, hk, hlt, a, hax, hva⟩; exact ⟨hk, hlt, a, ⟨x, hx, hax⟩, hva⟩

lemma touchIdx_mono (rp : RectParams L) {S₁ S₂ : Finset (OrbitAtom L)} (h : S₁ ⊆ S₂) :
    touchIdx rp S₁ ⊆ touchIdx rp S₂ := fun k hk => by
  rcases Finset.mem_filter.mp hk with ⟨hr, hlt, hv⟩
  exact Finset.mem_filter.mpr ⟨hr, hlt, Finset.biUnion_subset_biUnion_of_subset_left atomSites h hv⟩

/-- Crossing relation between orbit-atom clusters along the rectangle boundary `rp`. -/
def crossRelS (rp : RectParams L) (γ₁ γ₂ : Finset (OrbitAtom L)) : Prop :=
  Crosses (touchIdx rp γ₁) (touchIdx rp γ₂)

instance instDecidableCrossRelS (rp : RectParams L) : DecidableRel (crossRelS rp) :=
  fun _ _ => by unfold crossRelS; infer_instance

/-- Non-crossing admissible super-polymers for rectangle `rp`. -/
def SuperBox (rp : RectParams L) : Finset (Finset (OrbitAtom L)) := by
  classical exact (allOrbitAtoms L).powerset.filter fun S =>
    S.Nonempty ∧ AdmissibleAtoms rp S ∧
      ∀ γ₁ ∈ atomComponents S, ∀ γ₂ ∈ atomComponents S,
        Relation.ReflTransGen (fun A B => A ∈ atomComponents S ∧ B ∈ atomComponents S ∧ crossRelS rp A B) γ₁ γ₂

lemma mem_SuperBox {rp : RectParams L} {S : Finset (OrbitAtom L)} :
    S ∈ SuperBox rp ↔ S ⊆ allOrbitAtoms L ∧ S.Nonempty ∧ AdmissibleAtoms rp S ∧
      ∀ γ₁ ∈ atomComponents S, ∀ γ₂ ∈ atomComponents S,
        Relation.ReflTransGen (fun A B => A ∈ atomComponents S ∧ B ∈ atomComponents S ∧ crossRelS rp A B) γ₁ γ₂ := by
  classical simp [SuperBox]

/-- Super-polymer incompatibility: site-overlap or boundary-vertex crossing. -/
def superIncompat (rp : RectParams L) (S₁ S₂ : Finset (OrbitAtom L)) : Prop :=
  bulkIncompatR S₁ S₂ ∨ crossRelS rp S₁ S₂

instance instDecidableSuperIncompat (rp : RectParams L) : DecidableRel (superIncompat rp) :=
  fun _ _ => by unfold superIncompat; infer_instance

lemma superIncompat_refl (rp : RectParams L) (S : Finset (OrbitAtom L)) : superIncompat rp S S :=
  Or.inl (bulkIncompatR_refl S)

lemma superIncompat_symm (rp : RectParams L) {S₁ S₂ : Finset (OrbitAtom L)}
    (h : superIncompat rp S₁ S₂) : superIncompat rp S₂ S₁ :=
  h.elim (fun h => Or.inl (bulkIncompatR_symm h)) (fun h => Or.inr (crosses_symm h))

def SuperTouchC (rp : RectParams L) : Finset (Finset (OrbitAtom L)) :=
  (SuperBox rp).filter fun S => (touchIdx rp S).Nonempty

def BulkTouchC (rp : RectParams L) : Finset (Finset (OrbitAtom L)) :=
  (BulkBox L).filter fun γ => (touchIdx rp γ).Nonempty

def superCrossComp (rp : RectParams L) (Γ : Finset (Finset (OrbitAtom L)))
    (γ : Finset (OrbitAtom L)) : Finset (Finset (OrbitAtom L)) := by
  classical exact Γ.filter fun γ' =>
    Relation.ReflTransGen (fun A B => A ∈ Γ ∧ B ∈ Γ ∧ crossRelS rp A B) γ γ'

def superComponents (rp : RectParams L) (A : Finset (OrbitAtom L)) : Finset (Finset (OrbitAtom L)) := by
  classical exact ((atomComponents A).image (superCrossComp rp (atomComponents A))).image (fun 𝒞 => 𝒞.biUnion id)

private lemma reflTransGen_crossRelS_symm (rp : RectParams L) {Γ : Finset (Finset (OrbitAtom L))}
    {x y : Finset (OrbitAtom L)}
    (h : Relation.ReflTransGen (fun A B => A ∈ Γ ∧ B ∈ Γ ∧ crossRelS rp A B) x y) :
    Relation.ReflTransGen (fun A B => A ∈ Γ ∧ B ∈ Γ ∧ crossRelS rp A B) y x := by
  induction h with
  | refl => exact .refl
  | @tail u v _ huv ih => exact Relation.ReflTransGen.head ⟨huv.2.1, huv.1, crosses_symm huv.2.2⟩ ih

lemma atomComponents_of_superComp (rp : RectParams L) {A : Finset (OrbitAtom L)} (hA : A ⊆ allOrbitAtoms L)
    {γ₀ : Finset (OrbitAtom L)} (_hγ₀ : γ₀ ∈ atomComponents A) :
    atomComponents ((superCrossComp rp (atomComponents A) γ₀).biUnion id) =
      superCrossComp rp (atomComponents A) γ₀ := by
  refine eq_atomComponents_of_compatible (fun γ hγ => ?_) (fun γ₁ h₁ γ₂ h₂ hne => ?_)
  · exact atomComponents_mem_BulkBox hA (by classical exact (Finset.mem_filter.mp hγ).1)
  · exact atomComponents_compatible A γ₁ (by classical exact (Finset.mem_filter.mp h₁).1)
      γ₂ (by classical exact (Finset.mem_filter.mp h₂).1) hne

lemma superComponents_mem_SuperBox {rp : RectParams L} {A : Finset (OrbitAtom L)}
    (hA : AdmissibleAtoms rp A) {S : Finset (OrbitAtom L)} (hS : S ∈ superComponents rp A) :
    S ∈ SuperBox rp := by
  classical
  rcases Finset.mem_image.mp hS with ⟨𝒞, h𝒞, rfl⟩
  rcases Finset.mem_image.mp h𝒞 with ⟨γ₀, hγ₀, rfl⟩
  set 𝒞₀ := superCrossComp rp (atomComponents A) γ₀
  have hSubA : 𝒞₀.biUnion id ⊆ A := Finset.biUnion_subset.mpr fun γ hγ => by
    rw [← biUnion_atomComponents A]; exact Finset.subset_biUnion_of_mem id (Finset.mem_filter.mp hγ).1
  have hγ₀in : γ₀ ∈ 𝒞₀ := Finset.mem_filter.mpr ⟨hγ₀, .refl⟩
  have hNe : (𝒞₀.biUnion id).Nonempty := by
    obtain ⟨a, ha⟩ := (mem_BulkBox.mp (atomComponents_mem_BulkBox hA.1 hγ₀)).2.1
    exact ⟨a, Finset.mem_biUnion.mpr ⟨γ₀, hγ₀in, ha⟩⟩
  rw [mem_SuperBox]
  refine ⟨hSubA.trans hA.1, hNe, admissibleAtoms_subset hSubA hA, ?_⟩
  rw [atomComponents_of_superComp rp hA.1 hγ₀]
  intro γ₁ h₁ γ₂ h₂
  have hlift : ∀ {u v}, Relation.ReflTransGen (fun X Y => X ∈ atomComponents A ∧ Y ∈ atomComponents A ∧ crossRelS rp X Y) u v →
      Relation.ReflTransGen (fun X Y => X ∈ atomComponents A ∧ Y ∈ atomComponents A ∧ crossRelS rp X Y) γ₀ u →
      Relation.ReflTransGen (fun X Y => X ∈ 𝒞₀ ∧ Y ∈ 𝒞₀ ∧ crossRelS rp X Y) u v := fun hp => by
    induction hp with
    | refl => intro _; exact .refl
    | @tail p q hpq hstep ih =>
      intro h0p; exact (ih h0p).tail ⟨Finset.mem_filter.mpr ⟨hstep.1, h0p.trans hpq⟩,
        Finset.mem_filter.mpr ⟨hstep.2.1, (h0p.trans hpq).tail hstep⟩, hstep.2.2⟩
  exact hlift ((reflTransGen_crossRelS_symm rp (Finset.mem_filter.mp h₁).2).trans (Finset.mem_filter.mp h₂).2)
    (Finset.mem_filter.mp h₁).2

lemma superComponents_compatible (rp : RectParams L) {A : Finset (OrbitAtom L)} (_hA : A ⊆ allOrbitAtoms L) :
    IsCompatible (superIncompat rp) (superComponents rp A) := by
  classical
  intro S₁ h₁ S₂ h₂ hne hinc
  rcases Finset.mem_image.mp h₁ with ⟨_, hC₁, rfl⟩; rcases Finset.mem_image.mp hC₁ with ⟨γ₁, hγ₁, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨_, hC₂, rfl⟩; rcases Finset.mem_image.mp hC₂ with ⟨γ₂, hγ₂, rfl⟩
  set 𝒞₁ := superCrossComp rp (atomComponents A) γ₁; set 𝒞₂ := superCrossComp rp (atomComponents A) γ₂
  have hDisjC : Disjoint 𝒞₁ 𝒞₂ := Finset.disjoint_left.mpr fun γ hIn1 hIn2 => by
    apply hne; congr 1; ext x; simp only [𝒞₁, 𝒞₂, superCrossComp, Finset.mem_filter]
    have h12 := (Finset.mem_filter.mp hIn1).2.trans (reflTransGen_crossRelS_symm rp (Finset.mem_filter.mp hIn2).2)
    exact ⟨fun ⟨hx, h⟩ => ⟨hx, (reflTransGen_crossRelS_symm rp h12).trans h⟩, fun ⟨hx, h⟩ => ⟨hx, h12.trans h⟩⟩
  have hDisjV : Disjoint (polymerSites (𝒞₁.biUnion id)) (polymerSites (𝒞₂.biUnion id)) := by
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    rcases Finset.mem_biUnion.mp hv₁ with ⟨a₁, ha₁, hva₁⟩; rcases Finset.mem_biUnion.mp ha₁ with ⟨x₁, hx₁, hax₁⟩
    rcases Finset.mem_biUnion.mp hv₂ with ⟨a₂, ha₂, hva₂⟩; rcases Finset.mem_biUnion.mp ha₂ with ⟨x₂, hx₂, hax₂⟩
    have hneX : x₁ ≠ x₂ := fun h => Finset.disjoint_left.mp hDisjC hx₁ (h ▸ hx₂)
    exact atomComponents_compatible A x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1 hneX
      (Or.inr (Finset.not_disjoint_iff.mpr ⟨v, Finset.mem_biUnion.mpr ⟨a₁, hax₁, hva₁⟩, Finset.mem_biUnion.mpr ⟨a₂, hax₂, hva₂⟩⟩))
  rcases hinc with (hEq | hov) | hCr
  · exact hne hEq
  · exact hov hDisjV
  · have hTdisj : ∀ x₁ ∈ 𝒞₁, ∀ x₂ ∈ 𝒞₂, Disjoint (touchIdx rp x₁) (touchIdx rp x₂) := fun x₁ hx₁ x₂ hx₂ =>
      Finset.disjoint_left.mpr fun k hk₁ hk₂ => by
        rcases Finset.mem_filter.mp hk₁ with ⟨_, hlt, hv₁⟩; rcases Finset.mem_filter.mp hk₂ with ⟨_, _, hv₂⟩
        have hneX : x₁ ≠ x₂ := fun h => Finset.disjoint_left.mp hDisjC hx₁ (h ▸ hx₂)
        exact atomComponents_compatible A x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1 hneX
          (Or.inr (Finset.not_disjoint_iff.mpr ⟨rectVertAt rp ⟨k, hlt⟩, hv₁, hv₂⟩))
    have hConn : ∀ 𝒞 γ₀, 𝒞 = superCrossComp rp (atomComponents A) γ₀ → γ₀ ∈ atomComponents A →
        ∀ u ∈ 𝒞, ∀ v ∈ 𝒞, Relation.ReflTransGen (fun X Y => X ∈ 𝒞 ∧ Y ∈ 𝒞 ∧ Crosses (touchIdx rp X) (touchIdx rp Y)) u v := by
      intro 𝒞 γ₀ hEq hγ₀ u hu v hv; subst hEq
      have hlift : ∀ {p q}, Relation.ReflTransGen (fun X Y => X ∈ atomComponents A ∧ Y ∈ atomComponents A ∧ crossRelS rp X Y) p q →
          Relation.ReflTransGen (fun X Y => X ∈ atomComponents A ∧ Y ∈ atomComponents A ∧ crossRelS rp X Y) γ₀ p →
          Relation.ReflTransGen (fun X Y => X ∈ superCrossComp rp (atomComponents A) γ₀ ∧ Y ∈ superCrossComp rp (atomComponents A) γ₀ ∧ crossRelS rp X Y) p q := fun hp => by
        induction hp with
        | refl => intro _; exact .refl
        | @tail p q hpq hstep ih =>
          intro h0p; exact (ih h0p).tail ⟨Finset.mem_filter.mpr ⟨hstep.1, h0p.trans hpq⟩,
            Finset.mem_filter.mpr ⟨hstep.2.1, (h0p.trans hpq).tail hstep⟩, hstep.2.2⟩
      exact hlift ((reflTransGen_crossRelS_symm rp (Finset.mem_filter.mp hu).2).trans (Finset.mem_filter.mp hv).2) (Finset.mem_filter.mp hu).2
    rw [crossRelS, touchIdx_biUnion, touchIdx_biUnion] at hCr
    have hCr1 : ∃ x₁ ∈ 𝒞₁, Crosses (touchIdx rp x₁) (𝒞₂.biUnion (touchIdx rp)) :=
      (crosses_biUnion_iff 𝒞₁ (touchIdx rp) (hConn 𝒞₁ γ₁ rfl hγ₁) (𝒞₂.biUnion (touchIdx rp))
        (fun x₁ hx₁ => Finset.disjoint_right.mpr fun k hk => by
          rcases Finset.mem_biUnion.mp hk with ⟨x₂, hx₂, hkx₂⟩
          exact Finset.disjoint_right.mp (hTdisj x₁ hx₁ x₂ hx₂) hkx₂)).mp hCr
    rcases hCr1 with ⟨x₁, hx₁, hCrx₁⟩
    have hCr2 : ∃ x₂ ∈ 𝒞₂, Crosses (touchIdx rp x₂) (touchIdx rp x₁) :=
      (crosses_biUnion_iff 𝒞₂ (touchIdx rp) (hConn 𝒞₂ γ₂ rfl hγ₂) (touchIdx rp x₁)
        (fun x₂ hx₂ => (hTdisj x₁ hx₁ x₂ hx₂).symm)).mp (crosses_symm hCrx₁)
    rcases hCr2 with ⟨x₂, hx₂, hCrx₂⟩
    have hReach : Relation.ReflTransGen (fun X Y => X ∈ atomComponents A ∧ Y ∈ atomComponents A ∧ crossRelS rp X Y) γ₁ x₂ :=
      (Finset.mem_filter.mp hx₁).2.tail ⟨(Finset.mem_filter.mp hx₁).1, (Finset.mem_filter.mp hx₂).1, crosses_symm hCrx₂⟩
    exact Finset.disjoint_left.mp hDisjC (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx₂).1, hReach⟩) hx₂

lemma biUnion_superComponents (rp : RectParams L) (A : Finset (OrbitAtom L)) :
    (superComponents rp A).biUnion id = A := by
  classical
  ext a; simp only [Finset.mem_biUnion, superComponents, Finset.mem_image, id_eq]
  constructor
  · rintro ⟨_, ⟨_, ⟨γ₀, _, rfl⟩, rfl⟩, ha⟩
    rcases Finset.mem_biUnion.mp ha with ⟨γ, hγ, haγ⟩
    rw [← biUnion_atomComponents A]; exact Finset.mem_biUnion.mpr ⟨γ, (Finset.mem_filter.mp hγ).1, haγ⟩
  · intro ha; have hga : atomCompOf A a ∈ atomComponents A := Finset.mem_image_of_mem _ ha
    refine ⟨(superCrossComp rp (atomComponents A) (atomCompOf A a)).biUnion id,
      ⟨superCrossComp rp (atomComponents A) (atomCompOf A a), ⟨atomCompOf A a, hga, rfl⟩, rfl⟩, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨atomCompOf A a, Finset.mem_filter.mpr ⟨hga, .refl⟩,
      Finset.mem_filter.mpr ⟨ha, .refl⟩⟩

lemma eq_superComponents_of_compatible {rp : RectParams L} {Γ : Finset (Finset (OrbitAtom L))}
    (hSub : Γ ⊆ SuperBox rp) (hComp : IsCompatible (superIncompat rp) Γ) :
    superComponents rp (Γ.biUnion id) = Γ := by
  classical
  set A := Γ.biUnion id
  have hAC : atomComponents A = Γ.biUnion atomComponents := by
    have hBulkSub : Γ.biUnion atomComponents ⊆ BulkBox L := Finset.biUnion_subset.mpr fun S hS γ hγ =>
      atomComponents_mem_BulkBox (mem_SuperBox.mp (hSub hS)).1 hγ
    have hBulkComp : IsCompatible (@bulkIncompatR L) (Γ.biUnion atomComponents) := fun γ₁ h₁ γ₂ h₂ hne => by
      rcases Finset.mem_biUnion.mp h₁ with ⟨S₁, hS₁, hγ₁⟩; rcases Finset.mem_biUnion.mp h₂ with ⟨S₂, hS₂, hγ₂⟩
      by_cases hEq : S₁ = S₂
      · subst hEq; exact atomComponents_compatible S₁ γ₁ hγ₁ γ₂ hγ₂ hne
      · intro hinc; rcases hinc with rfl | hov; (exact hne rfl)
        apply hComp S₁ hS₁ S₂ hS₂ hEq; left; right
        rcases Finset.not_disjoint_iff.mp hov with ⟨v, hv₁, hv₂⟩
        refine Finset.not_disjoint_iff.mpr ⟨v, ?_, ?_⟩
        · exact Finset.biUnion_subset_biUnion_of_subset_left atomSites (by rw [← biUnion_atomComponents S₁]; exact Finset.subset_biUnion_of_mem id hγ₁) hv₁
        · exact Finset.biUnion_subset_biUnion_of_subset_left atomSites (by rw [← biUnion_atomComponents S₂]; exact Finset.subset_biUnion_of_mem id hγ₂) hv₂
    have hbiU : (Γ.biUnion atomComponents).biUnion id = A := by
      ext a; simp only [A, Finset.mem_biUnion, id_eq]; constructor
      · rintro ⟨γ, ⟨S, hS, hγ⟩, ha⟩; exact ⟨S, hS, biUnion_atomComponents S ▸ Finset.mem_biUnion.mpr ⟨γ, hγ, ha⟩⟩
      · rintro ⟨S, hS, ha⟩; rw [← biUnion_atomComponents S] at ha
        rcases Finset.mem_biUnion.mp ha with ⟨γ, hγ, haγ⟩; exact ⟨γ, ⟨S, hS, hγ⟩, haγ⟩
    rw [← hbiU, eq_atomComponents_of_compatible hBulkSub hBulkComp]
  have hcomp_eq : ∀ S ∈ Γ, ∀ γ ∈ atomComponents S, superCrossComp rp (atomComponents A) γ = atomComponents S := fun S hS γ hγ => by
    ext γ'; simp only [superCrossComp, Finset.mem_filter]; constructor
    · rintro ⟨_, hpath⟩
      have hstay : ∀ {u v}, Relation.ReflTransGen (fun X Y => X ∈ atomComponents A ∧ Y ∈ atomComponents A ∧ crossRelS rp X Y) u v →
          u ∈ atomComponents S → v ∈ atomComponents S := fun hp => by
        induction hp with
        | refl => exact id
        | @tail p q _ hstep ih =>
          intro hu; have hpS := ih hu
          have hqIn : q ∈ Γ.biUnion atomComponents := hAC ▸ hstep.2.1
          rcases Finset.mem_biUnion.mp hqIn with ⟨S', hS', hqS'⟩
          by_cases hEq : S' = S; (exact hEq ▸ hqS')
          exfalso; apply hComp S hS S' hS' (Ne.symm hEq); right
          exact crosses_mono (touchIdx_mono rp (by rw [← biUnion_atomComponents S]; exact Finset.subset_biUnion_of_mem id hpS))
            (touchIdx_mono rp (by rw [← biUnion_atomComponents S']; exact Finset.subset_biUnion_of_mem id hqS')) hstep.2.2
      exact hstay hpath hγ
    · intro hγ'S; refine ⟨hAC ▸ Finset.mem_biUnion.mpr ⟨S, hS, hγ'S⟩, ?_⟩
      have hlift : ∀ {u v}, Relation.ReflTransGen (fun X Y => X ∈ atomComponents S ∧ Y ∈ atomComponents S ∧ crossRelS rp X Y) u v →
          Relation.ReflTransGen (fun X Y => X ∈ atomComponents A ∧ Y ∈ atomComponents A ∧ crossRelS rp X Y) u v := fun hp => by
        induction hp with
        | refl => exact .refl
        | @tail p q _ hstep ih =>
          exact ih.tail ⟨hAC ▸ Finset.mem_biUnion.mpr ⟨S, hS, hstep.1⟩, hAC ▸ Finset.mem_biUnion.mpr ⟨S, hS, hstep.2.1⟩, hstep.2.2⟩
      exact hlift ((mem_SuperBox.mp (hSub hS)).2.2.2 γ hγ γ' hγ'S)
  ext S; simp only [superComponents, Finset.mem_image]; constructor
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    rcases Finset.mem_biUnion.mp (hAC ▸ hγ) with ⟨S', hS', hγS'⟩
    rwa [hcomp_eq S' hS' γ hγS', biUnion_atomComponents S']
  · intro hS
    obtain ⟨a, ha⟩ := (mem_SuperBox.mp (hSub hS)).2.1
    have hγS : atomCompOf S a ∈ atomComponents S := Finset.mem_image_of_mem _ ha
    refine ⟨atomComponents S, ⟨atomCompOf S a, hAC ▸ Finset.mem_biUnion.mpr ⟨S, hS, hγS⟩, hcomp_eq S hS _ hγS⟩,
      biUnion_atomComponents S⟩

/-- Untouched super-polymers coincide identically with untouched bulk polymers. -/
theorem superBox_sdiff_eq_bulkBox_sdiff (rp : RectParams L) :
    SuperBox rp \ SuperTouchC rp = BulkBox L \ BulkTouchC rp := by
  ext S; constructor
  · intro hS; rcases Finset.mem_sdiff.mp hS with ⟨hSB, hNotST⟩
    have hTEmp : touchIdx rp S = ∅ := by
      by_contra hNe; exact hNotST (Finset.mem_filter.mpr ⟨hSB, Finset.nonempty_iff_ne_empty.mpr hNe⟩)
    rcases mem_SuperBox.mp hSB with ⟨hSub, hNe, _, hConn⟩
    have hOne : ∀ γ₁ ∈ atomComponents S, ∀ γ₂ ∈ atomComponents S, γ₁ = γ₂ := fun γ₁ h₁ γ₂ h₂ => by
      cases hConn γ₁ h₁ γ₂ h₂ with
      | refl => rfl
      | tail _ hAB =>
        have hSubT : touchIdx rp γ₂ ⊆ touchIdx rp S :=
          touchIdx_mono rp (by rw [← biUnion_atomComponents S]; exact Finset.subset_biUnion_of_mem id h₂)
        have h0 : touchIdx rp γ₂ = ∅ := Finset.subset_empty.mp (hTEmp ▸ hSubT)
        have hCr := hAB.2.2; rw [crossRelS, h0] at hCr; exact absurd hCr (not_crosses_empty_right _)
    obtain ⟨a, ha⟩ := hNe; have hγ₀ : atomCompOf S a ∈ atomComponents S := Finset.mem_image_of_mem _ ha
    have hSEq : S = atomCompOf S a := by
      conv_lhs => rw [← biUnion_atomComponents S]
      ext x; simp only [Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨γ, hγ, hx⟩ => hOne γ hγ _ hγ₀ ▸ hx, fun hx => ⟨_, hγ₀, hx⟩⟩
    refine Finset.mem_sdiff.mpr ⟨hSEq ▸ atomComponents_mem_BulkBox hSub hγ₀, fun hBT => ?_⟩
    rcases (Finset.mem_filter.mp hBT).2 with ⟨r, hr⟩; rw [hTEmp] at hr; exact Finset.notMem_empty r hr
  · intro hS; rcases Finset.mem_sdiff.mp hS with ⟨hBB, hNotBT⟩
    have hTEmp : touchIdx rp S = ∅ := by
      by_contra hNe; exact hNotBT (Finset.mem_filter.mpr ⟨hBB, Finset.nonempty_iff_ne_empty.mpr hNe⟩)
    have hAdm : AdmissibleAtoms rp S := ⟨(mem_BulkBox.mp hBB).1, fun k hk _ => by
      have hv : rectVertAt rp k ∈ polymerSites S := Finset.mem_biUnion.mpr ⟨onLoopAtom rp k, hk,
        Finset.mem_biUnion.mpr ⟨rectLinkAt rp k, Finset.mem_singleton_self _, rectVertAt_mem_linkSites_rectLinkAt rp k⟩⟩
      have hmem : k.1 ∈ touchIdx rp S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.2, k.2, hv⟩
      rw [hTEmp] at hmem; exact Finset.notMem_empty _ hmem⟩
    have hSingle : atomComponents S = {S} := by
      have h := eq_atomComponents_of_compatible (Γ := {S}) (by simp [hBB])
        (fun a ha b hb hne => absurd (by simp at ha hb; rw [ha, hb]) hne)
      simpa using h
    have hInSB : S ∈ SuperBox rp := mem_SuperBox.mpr ⟨(mem_BulkBox.mp hBB).1, (mem_BulkBox.mp hBB).2.1, hAdm,
      fun a ha b hb => by rw [hSingle] at ha hb; simp at ha hb; rw [ha, hb]⟩
    refine Finset.mem_sdiff.mpr ⟨hInSB, fun hST => ?_⟩
    rcases (Finset.mem_filter.mp hST).2 with ⟨r, hr⟩; rw [hTEmp] at hr; exact Finset.notMem_empty r hr

lemma sum_admissible_eq_superZ (rp : RectParams L) (f z : Finset (OrbitAtom L) → ℂ)
    (hfac : ∀ A, AdmissibleAtoms rp A → f A = ∏ S ∈ superComponents rp A, z S) :
    ∑ A ∈ (allOrbitAtoms L).powerset.filter (AdmissibleAtoms rp), f A =
      polymerZ (superIncompat rp) z (SuperBox rp) := by
  unfold polymerZ
  refine Finset.sum_bij (fun A _ => superComponents rp A) ?_ ?_ ?_ ?_
  · intro A hA
    have hAdm : AdmissibleAtoms rp A := (Finset.mem_filter.mp hA).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun S hS => superComponents_mem_SuperBox hAdm hS,
      superComponents_compatible rp hAdm.1⟩
  · intro A₁ _ A₂ _ heq; rw [← biUnion_superComponents rp A₁, ← biUnion_superComponents rp A₂, heq]
  · intro Γ hΓ; rcases Finset.mem_filter.mp hΓ with ⟨hΓS, hΓC⟩
    have hSubS : Γ ⊆ SuperBox rp := Finset.mem_powerset.mp hΓS
    have hAdmU : AdmissibleAtoms rp (Γ.biUnion id) := by
      refine ⟨Finset.biUnion_subset.mpr fun S hS => (mem_SuperBox.mp (hSubS hS)).1, fun k hk hpl => ?_⟩
      rcases Finset.mem_biUnion.mp hk with ⟨S₁, hS₁, hk₁⟩
      rcases Finset.mem_biUnion.mp hpl with ⟨a, ha, hea⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp ha).1 with ⟨S₂, hS₂, ha₂⟩
      by_cases hEq : S₁ = S₂
      · subst hEq; exact (mem_SuperBox.mp (hSubS hS₁)).2.2.1.2 k hk₁
          (Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨ha₂, (Finset.mem_filter.mp ha).2⟩, hea⟩)
      · apply hΓC S₁ hS₁ S₂ hS₂ hEq; left; right
        exact Finset.not_disjoint_iff.mpr ⟨(rectLinkAt rp k).2.1,
          Finset.mem_biUnion.mpr ⟨onLoopAtom rp k, hk₁, Finset.mem_biUnion.mpr ⟨rectLinkAt rp k, Finset.mem_singleton_self _, by simp [linkSites4D]⟩⟩,
          Finset.mem_biUnion.mpr ⟨a, ha₂, Finset.mem_biUnion.mpr ⟨rectLinkAt rp k, hea, by simp [linkSites4D]⟩⟩⟩
    exact ⟨Γ.biUnion id, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAdmU.1, hAdmU⟩,
      eq_superComponents_of_compatible hSubS hΓC⟩
  · intro A hA; exact hfac A (Finset.mem_filter.mp hA).2

end SuperPolymerSpace


end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
