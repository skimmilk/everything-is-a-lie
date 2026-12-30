/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftSubBoxHelpers
import SymmetryPhysics.LatticeGauge.U1Coulomb.Box4DVillainAreaLaw
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.PolymerLogTelescoping

/-!
# Connected Plaquette Polymers & Exact Cold-BC Dual Factorization on `Λ_L`

Decomposes every closed dual integer 2-cochain `m ∈ ker(d₁*)` (cold / zero-exterior boundary
conditions on `Λ_L`) into pairwise edge-disjoint connected plaquette polymers `γ : PlaqPolymer L`
and proves the exact polymer ratio formula for the free-boundary 4D `U(1)` Villain 't Hooft loop:

1. `k2DecompEquiv`: exact bijection between `{ m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 }` and
   `Σ Γ : { Γ : Finset (PlaqPolymer L) // IsCompatible incompat2 Γ }, (γ : Γ.1) → Supp2 γ.1`.
2. `dual_m_cos_eq_polymerZR` & `u1ThooftExpect_eq_polymerZR_ratio`:
   `u1ThooftExpect L β α f = polymerZR incompat2 (plaqPolyActCos L β α f) univ / polymerZR incompat2 (plaqPolyAct0 L β) univ`.
-/

open scoped Real ENNReal BigOperators Topology

namespace SymmetryPhysics.LatticeGauge.U1ThooftDuality

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy

noncomputable section

section PlaqPolymers

/-- Connectedness of a nonempty plaquette finset under edge-sharing `boxPlaqAdj`. -/
def IsConnectedPlaq {L : Fin 4 → ℕ} (γ : Finset (BoxCell L 2)) : Prop :=
  γ.Nonempty ∧ ∀ p ∈ γ, ∀ q ∈ γ,
    Relation.ReflTransGen (fun a b => a ∈ γ ∧ b ∈ γ ∧ boxPlaqAdj a b) p q

/-- Edge-connected plaquette polymer on `Λ_L`. -/
abbrev PlaqPolymer (L : Fin 4 → ℕ) := { γ : Finset (BoxCell L 2) // IsConnectedPlaq γ }

instance instDecidablePredIsConnectedPlaq {L : Fin 4 → ℕ} : DecidablePred (@IsConnectedPlaq L) :=
  fun _ => Classical.propDecidable _

instance instDecidableEqPlaqPolymer {L : Fin 4 → ℕ} : DecidableEq (PlaqPolymer L) :=
  Subtype.instDecidableEq

instance instFintypePlaqPolymer {L : Fin 4 → ℕ} : Fintype (PlaqPolymer L) :=
  Subtype.fintype (@IsConnectedPlaq L)

/-- Reflexive symmetric incompatibility: two plaquette polymers share an edge (or plaquette). -/
def incompat2 {L : Fin 4 → ℕ} (γ₁ γ₂ : PlaqPolymer L) : Prop :=
  ∃ p ∈ γ₁.1, ∃ q ∈ γ₂.1, boxPlaqAdj p q

instance instDecidableIncompat2 {L : Fin 4 → ℕ} : DecidableRel (@incompat2 L) := fun _ _ => by
  unfold incompat2; infer_instance

lemma boxPlaqAdj_refl {L : Fin 4 → ℕ} (p : BoxCell L 2) : boxPlaqAdj p p := by
  obtain ⟨μ, hμ⟩ := Finset.card_pos.mp (by rw [p.1.1.2]; decide : 0 < p.1.1.1.card)
  refine ⟨boxFaceMinus p μ hμ, ?_, ?_⟩ <;>
    exact Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by rw [dif_pos hμ]; simp⟩

lemma incompat2_refl {L : Fin 4 → ℕ} (γ : PlaqPolymer L) : incompat2 γ γ :=
  let ⟨p, hp⟩ := γ.2.1; ⟨p, hp, p, hp, boxPlaqAdj_refl p⟩

lemma incompat2_symm {L : Fin 4 → ℕ} (γ₁ γ₂ : PlaqPolymer L) (h : incompat2 γ₁ γ₂) :
    incompat2 γ₂ γ₁ :=
  let ⟨p, hp, q, hq, hadj⟩ := h; ⟨q, hq, p, hp, boxPlaqAdj_symm hadj⟩

/-- Fiber of closed dual integer 2-cochains `m ∈ ker(d₁*)` with exact support `γ.1`. -/
abbrev Supp2 {L : Fin 4 → ℕ} (γ : PlaqPolymer L) :=
  { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 ∧ ∀ p : BoxCell L 2, m p ≠ 0 ↔ p ∈ γ.1 }

/-- Sign-flip involution `m ↦ -m` on `Supp2 γ`. -/
def negSupp2 {L : Fin 4 → ℕ} (γ : PlaqPolymer L) : Supp2 γ ≃ Supp2 γ where
  toFun m := ⟨-m.1, by rw [map_neg, m.2.1, neg_zero], fun p => by simp [m.2.2 p]⟩
  invFun m := ⟨-m.1, by rw [map_neg, m.2.1, neg_zero], fun p => by simp [m.2.2 p]⟩
  left_inv m := Subtype.ext (neg_neg _)
  right_inv m := Subtype.ext (neg_neg _)

private lemma adj2Rel_symm {L : Fin 4 → ℕ} {S : Finset (BoxCell L 2)} {a b : BoxCell L 2}
    (h : Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ boxPlaqAdj x y) a b) :
    Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ boxPlaqAdj x y) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, boxPlaqAdj_symm hstep.2.2⟩ ih

/-- Connected component of `p ∈ S` inside `S` under `boxPlaqAdj`. -/
def comp2Of {L : Fin 4 → ℕ} (S : Finset (BoxCell L 2)) (p : BoxCell L 2) : Finset (BoxCell L 2) :=
  by classical exact S.filter fun q => Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ boxPlaqAdj x y) p q

lemma mem_comp2Of_iff {L : Fin 4 → ℕ} {S : Finset (BoxCell L 2)} {p q : BoxCell L 2} :
    q ∈ comp2Of S p ↔
      q ∈ S ∧ Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ boxPlaqAdj x y) p q := by
  classical simp [comp2Of]

lemma isConnectedPlaq_comp2Of {L : Fin 4 → ℕ} {S : Finset (BoxCell L 2)} {p : BoxCell L 2}
    (hp : p ∈ S) : IsConnectedPlaq (comp2Of S p) := by
  classical
  refine ⟨⟨p, Finset.mem_filter.mpr ⟨hp, .refl⟩⟩, fun u hu v hv => ?_⟩
  have hu' := (Finset.mem_filter.mp hu).2; have hv' := (Finset.mem_filter.mp hv).2
  have hLift : ∀ {a b}, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ boxPlaqAdj x y) a b →
      a ∈ comp2Of S p →
      Relation.ReflTransGen (fun x y => x ∈ comp2Of S p ∧ y ∈ comp2Of S p ∧ boxPlaqAdj x y) a b := fun {a b} h ha => by
    induction h with
    | refl => exact .refl
    | tail h1 hstep ih =>
      have ha1 := Finset.mem_filter.mp ha
      exact Relation.ReflTransGen.tail ih
        ⟨Finset.mem_filter.mpr ⟨hstep.1, ha1.2.trans h1⟩,
         Finset.mem_filter.mpr ⟨hstep.2.1, (ha1.2.trans h1).tail hstep⟩, hstep.2.2⟩
  exact hLift ((adj2Rel_symm hu').trans hv') hu

lemma comp2Of_eq_of_mem {L : Fin 4 → ℕ} {S : Finset (BoxCell L 2)} {p q : BoxCell L 2}
    (hq : q ∈ comp2Of S p) : comp2Of S q = comp2Of S p := by
  classical
  have hq' := (Finset.mem_filter.mp hq).2
  ext x; simp only [comp2Of, Finset.mem_filter]
  exact ⟨fun ⟨hx, hqx⟩ => ⟨hx, hq'.trans hqx⟩, fun ⟨hx, hpx⟩ => ⟨hx, (adj2Rel_symm hq').trans hpx⟩⟩

/-- Support finset of a 2-cochain `m`. -/
def supp2Of {L : Fin 4 → ℕ} (m : BCochain ℤ L 2) : Finset (BoxCell L 2) :=
  Finset.univ.filter fun p => m p ≠ 0

lemma bdAdj1_restrict_comp2 {L : Fin 4 → ℕ} {m : BCochain ℤ L 2} (hClosed : bdAdj ℤ L 1 m = 0)
    (p₀ : BoxCell L 2) :
    bdAdj ℤ L 1 (fun p => if p ∈ comp2Of (supp2Of m) p₀ then m p else 0) = 0 := by
  classical
  ext e; rw [Pi.zero_apply]
  let C := comp2Of (supp2Of m) p₀
  by_cases hHit : ∃ p ∈ C, e ∈ boxPlaqEdges p
  · obtain ⟨p₁, hp₁C, hep₁⟩ := hHit
    have hEq : ∀ q : BoxCell L 2, e ∈ boxPlaqEdges q → (if q ∈ C then m q else 0) = m q := fun q heq => by
      by_cases hmq : m q = 0
      · simp [hmq]
      · have hqS : q ∈ supp2Of m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmq⟩
        have hp₁S : p₁ ∈ supp2Of m := (Finset.mem_filter.mp hp₁C).1
        exact if_pos (Finset.mem_filter.mpr ⟨hqS, (Finset.mem_filter.mp hp₁C).2.tail ⟨hp₁S, hqS, ⟨e, hep₁, heq⟩⟩⟩)
    have hSame : bdAdj ℤ L 1 (fun p => if p ∈ C then m p else 0) e = bdAdj ℤ L 1 m e := by
      simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun μ _ => ?_
      by_cases hμ : μ ∉ e.1.1.1
      · rw [dif_pos hμ, dif_pos hμ]
        have hB : (if hpos : 0 < (e.1.2 μ).val then (if boxCofaceBack e μ hμ hpos ∈ C then m (boxCofaceBack e μ hμ hpos) else 0) else 0) =
            if hpos : 0 < (e.1.2 μ).val then m (boxCofaceBack e μ hμ hpos) else 0 := by
          by_cases hp : 0 < (e.1.2 μ).val
          · rw [dif_pos hp, dif_pos hp]
            exact hEq _ ((mem_boxPlaqEdges_iff_mem_edgeIncPlaqs _ e).mpr
              (Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by rw [dif_pos hμ]; simp [hp]⟩))
          · rw [dif_neg hp, dif_neg hp]
        have hF : (if hlt : (e.1.2 μ).val + 1 < L μ then (if boxCofaceFwd e μ hμ hlt ∈ C then m (boxCofaceFwd e μ hμ hlt) else 0) else 0) =
            if hlt : (e.1.2 μ).val + 1 < L μ then m (boxCofaceFwd e μ hμ hlt) else 0 := by
          by_cases hl : (e.1.2 μ).val + 1 < L μ
          · rw [dif_pos hl, dif_pos hl]
            exact hEq _ ((mem_boxPlaqEdges_iff_mem_edgeIncPlaqs _ e).mpr
              (Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by rw [dif_pos hμ]; simp [hl]⟩))
          · rw [dif_neg hl, dif_neg hl]
        rw [hB, hF]
      · rw [dif_neg hμ, dif_neg hμ]
    rw [hSame, hClosed, Pi.zero_apply]
  · push Not at hHit
    simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases hμ : μ ∉ e.1.1.1
    · rw [dif_pos hμ]
      have hB : (if hpos : 0 < (e.1.2 μ).val then (if boxCofaceBack e μ hμ hpos ∈ C then m (boxCofaceBack e μ hμ hpos) else 0) else 0) = 0 := by
        split_ifs with hp hc
        · exact absurd ((mem_boxPlaqEdges_iff_mem_edgeIncPlaqs _ e).mpr
            (Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by rw [dif_pos hμ]; simp [hp]⟩)) (hHit _ hc)
        · rfl
        · rfl
      have hF : (if hlt : (e.1.2 μ).val + 1 < L μ then (if boxCofaceFwd e μ hμ hlt ∈ C then m (boxCofaceFwd e μ hμ hlt) else 0) else 0) = 0 := by
        split_ifs with hl hc
        · exact absurd ((mem_boxPlaqEdges_iff_mem_edgeIncPlaqs _ e).mpr
            (Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by rw [dif_pos hμ]; simp [hl]⟩)) (hHit _ hc)
        · rfl
        · rfl
      rw [hB, hF, sub_self, mul_zero]
    · rw [dif_neg hμ]

/-- Connected components of a closed integer 2-cochain as a compatible polymer family. -/
noncomputable def k2ToComp (L : Fin 4 → ℕ) (m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 }) :
    { Γ : Finset (PlaqPolymer L) // IsCompatible incompat2 Γ } :=
  ⟨(supp2Of m.1).attach.image fun p => ⟨comp2Of (supp2Of m.1) p.1, isConnectedPlaq_comp2Of p.2⟩,
    fun γ₁ h₁ γ₂ h₂ hne hInc => by
      rcases Finset.mem_image.mp h₁ with ⟨p₁, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨p₂, _, rfl⟩
      rcases hInc with ⟨q₁, hq₁, q₂, hq₂, hadj⟩
      have hq₁' := mem_comp2Of_iff.mp hq₁; have hq₂' := mem_comp2Of_iff.mp hq₂
      have hp₂In : p₂.1 ∈ comp2Of (supp2Of m.1) p₁.1 := mem_comp2Of_iff.mpr
        ⟨p₂.2, (hq₁'.2.tail ⟨hq₁'.1, hq₂'.1, hadj⟩).trans (adj2Rel_symm hq₂'.2)⟩
      exact hne (Subtype.ext (comp2Of_eq_of_mem hp₂In).symm)⟩

/-- Forward map of the connected-component decomposition on `ker(d₁*)`. -/
noncomputable def k2DecompToFun (L : Fin 4 → ℕ)
    (m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 }) :
    Σ Γ : { Γ : Finset (PlaqPolymer L) // IsCompatible incompat2 Γ }, (γ : Γ.1) → Supp2 γ.1 :=
  ⟨k2ToComp L m, fun γ =>
    ⟨fun p => if p ∈ γ.1.1 then m.1 p else 0, by
        rcases Finset.mem_image.mp γ.2 with ⟨p₀, _, hp₀⟩
        rw [← congrArg Subtype.val hp₀]; exact bdAdj1_restrict_comp2 m.2 p₀.1,
      fun p => by
        dsimp only
        by_cases hp : p ∈ γ.1.1
        · rw [if_pos hp]; simp only [hp, iff_true]
          rcases Finset.mem_image.mp γ.2 with ⟨p₀, _, hp₀⟩
          rw [← congrArg Subtype.val hp₀] at hp
          exact (Finset.mem_filter.mp (mem_comp2Of_iff.mp hp).1).2
        · simp [hp]⟩⟩

/-- Inverse map of the connected-component decomposition on `ker(d₁*)`. -/
def k2DecompInvFun (L : Fin 4 → ℕ) :
    (Σ Γ : { Γ : Finset (PlaqPolymer L) // IsCompatible incompat2 Γ }, (γ : Γ.1) → Supp2 γ.1) →
      { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 } :=
  fun ⟨Γ, f⟩ => ⟨fun p => ∑ γ : Γ.1, (f γ).1 p, by
    rw [show (fun p => ∑ γ : Γ.1, (f γ).1 p) = ∑ γ : Γ.1, (f γ).1 from by ext p; simp, map_sum]
    exact Finset.sum_eq_zero fun γ _ => (f γ).2.1⟩

private lemma sigma_supp2_ext {L : Fin 4 → ℕ}
    {Γ₁ Γ₂ : { Γ : Finset (PlaqPolymer L) // IsCompatible incompat2 Γ }}
    {f₁ : (γ : Γ₁.1) → Supp2 γ.1} {f₂ : (γ : Γ₂.1) → Supp2 γ.1}
    (hΓ : Γ₁ = Γ₂)
    (hf : ∀ (γ : PlaqPolymer L) (h₁ : γ ∈ Γ₁.1) (h₂ : γ ∈ Γ₂.1), (f₁ ⟨γ, h₁⟩).1 = (f₂ ⟨γ, h₂⟩).1) :
    (⟨Γ₁, f₁⟩ : Σ Γ : { Γ : Finset (PlaqPolymer L) // IsCompatible incompat2 Γ }, (γ : Γ.1) → Supp2 γ.1) =
      ⟨Γ₂, f₂⟩ := by
  subst hΓ
  congr 1
  funext ⟨γ, hγ⟩
  exact Subtype.ext (hf γ hγ hγ)

private theorem k2Decomp_left_inv (L : Fin 4 → ℕ)
    (m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 }) :
    k2DecompInvFun L (k2DecompToFun L m) = m := by
  apply Subtype.ext; ext p
  simp only [k2DecompInvFun, k2DecompToFun]
  by_cases hmp : m.1 p = 0
  · rw [hmp]
    exact Finset.sum_eq_zero fun γ _ => by simp
  · have hpS : p ∈ supp2Of m.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmp⟩
    let γ₀ : PlaqPolymer L := ⟨comp2Of (supp2Of m.1) p, isConnectedPlaq_comp2Of hpS⟩
    have hγ₀ : γ₀ ∈ (k2ToComp L m).1 :=
      Finset.mem_image.mpr ⟨⟨p, hpS⟩, Finset.mem_attach _ _, rfl⟩
    rw [Finset.sum_eq_single ⟨γ₀, hγ₀⟩]
    · exact if_pos (mem_comp2Of_iff.mpr ⟨hpS, .refl⟩)
    · intro γ _ hne; split_ifs with hpγ
      · exfalso; apply hne; apply Subtype.ext
        rcases Finset.mem_image.mp γ.2 with ⟨p₁, _, hp₁⟩
        have hEq : γ.1.1 = comp2Of (supp2Of m.1) p₁.1 := (congrArg Subtype.val hp₁).symm
        rw [hEq] at hpγ; exact Subtype.ext (hEq.trans (comp2Of_eq_of_mem hpγ).symm)
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem k2Decomp_right_inv (L : Fin 4 → ℕ)
    (x : Σ Γ : { Γ : Finset (PlaqPolymer L) // IsCompatible incompat2 Γ }, (γ : Γ.1) → Supp2 γ.1) :
    k2DecompToFun L (k2DecompInvFun L x) = x := by
  rcases x with ⟨Γ, f⟩
  let m : BCochain ℤ L 2 := fun p => ∑ γ : Γ.1, (f γ).1 p
  have hDisj : ∀ (γ₁ γ₂ : Γ.1), γ₁ ≠ γ₂ → Disjoint γ₁.1.1 γ₂.1.1 := fun γ₁ γ₂ hne =>
    Finset.disjoint_left.mpr fun p hp₁ hp₂ =>
      Γ.2 γ₁.1 γ₁.2 γ₂.1 γ₂.2 (fun h => hne (Subtype.ext h)) ⟨p, hp₁, p, hp₂, boxPlaqAdj_refl p⟩
  have hmVal : ∀ (γ : Γ.1) (p : BoxCell L 2), p ∈ γ.1.1 → m p = (f γ).1 p := fun γ p hp => by
    dsimp only [m]; rw [Finset.sum_eq_single γ]
    · intro γ' _ hne; by_contra hne0
      exact Finset.disjoint_left.mp (hDisj γ γ' hne.symm) hp (((f γ').2.2 p).mp hne0)
    · intro h; exact absurd (Finset.mem_univ γ) h
  have hSuppEq : ∀ p, p ∈ supp2Of m ↔ ∃ γ : Γ.1, p ∈ γ.1.1 := fun p => by
    simp only [supp2Of, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · intro hmp; by_contra hAll; push Not at hAll
      apply hmp; exact Finset.sum_eq_zero fun γ _ => by
        by_contra hne0; exact hAll γ (((f γ).2.2 p).mp hne0)
    · rintro ⟨γ, hp⟩; rw [hmVal γ p hp]; exact ((f γ).2.2 p).mpr hp
  have hCompEq : ∀ (γ : Γ.1) (p : BoxCell L 2), p ∈ γ.1.1 → comp2Of (supp2Of m) p = γ.1.1 := fun γ p hp => by
    ext q; simp only [mem_comp2Of_iff]; constructor
    · rintro ⟨_, hPath⟩
      have hStay : ∀ {a b}, Relation.ReflTransGen (fun x y => x ∈ supp2Of m ∧ y ∈ supp2Of m ∧ boxPlaqAdj x y) a b →
          a ∈ γ.1.1 → b ∈ γ.1.1 := fun {a b} h ha => by
        induction h with
        | refl => exact ha
        | tail _ hstep ih =>
          obtain ⟨γ', hb⟩ := (hSuppEq _).mp hstep.2.1
          have hEqγ : γ' = γ := by
            by_contra hne
            exact Γ.2 γ.1 γ.2 γ'.1 γ'.2 (fun h => hne (Subtype.ext h.symm))
              ⟨_, ih, _, hb, hstep.2.2⟩
          exact hEqγ ▸ hb
      exact hStay hPath hp
    · intro hq
      refine ⟨(hSuppEq q).mpr ⟨γ, hq⟩, ?_⟩
      have hLift : ∀ {b}, Relation.ReflTransGen (fun a b => a ∈ γ.1.1 ∧ b ∈ γ.1.1 ∧ boxPlaqAdj a b) p b →
          Relation.ReflTransGen (fun x y => x ∈ supp2Of m ∧ y ∈ supp2Of m ∧ boxPlaqAdj x y) p b := fun {b} h => by
        induction h with
        | refl => exact .refl
        | tail _ hstep ih => exact ih.tail ⟨(hSuppEq _).mpr ⟨γ, hstep.1⟩,
            (hSuppEq _).mpr ⟨γ, hstep.2.1⟩, hstep.2.2⟩
      exact hLift (γ.1.2.2 p hp q hq)
  have hΓEq : k2ToComp L (k2DecompInvFun L ⟨Γ, f⟩) = Γ := Subtype.ext (by
    ext γ
    simp only [k2ToComp, k2DecompInvFun, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨⟨p, hp⟩, rfl⟩
      obtain ⟨γ', hp'⟩ := (hSuppEq p).mp hp
      have hEq : (⟨comp2Of (supp2Of m) p, isConnectedPlaq_comp2Of hp⟩ : PlaqPolymer L) = γ'.1 :=
        Subtype.ext (hCompEq γ' p hp')
      exact hEq ▸ γ'.2
    · intro hγ; obtain ⟨p, hp⟩ := γ.2.1
      have hpS : p ∈ supp2Of m := (hSuppEq p).mpr ⟨⟨γ, hγ⟩, hp⟩
      exact ⟨⟨p, hpS⟩, Subtype.ext (hCompEq ⟨γ, hγ⟩ p hp)⟩)
  refine sigma_supp2_ext hΓEq fun γ h₁ h₂ => ?_
  ext p
  simp only [k2DecompInvFun]
  by_cases hp : p ∈ γ.1
  · rw [if_pos hp]; exact hmVal ⟨γ, h₂⟩ p hp
  · rw [if_neg hp]; symm; by_contra hne; exact hp (((f ⟨γ, h₂⟩).2.2 p).mp hne)

/-- Exact connected-component bijection between `ker(d₁*)` and compatible families of plaquette
polymers with non-vanishing closed integer 2-cochains on each component. -/
noncomputable def k2DecompEquiv (L : Fin 4 → ℕ) :
    { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 } ≃
      Σ Γ : { Γ : Finset (PlaqPolymer L) // IsCompatible incompat2 Γ }, (γ : Γ.1) → Supp2 γ.1 where
  toFun := k2DecompToFun L
  invFun := k2DecompInvFun L
  left_inv := k2Decomp_left_inv L
  right_inv := k2Decomp_right_inv L

/-- Unperturbed plaquette polymer activity `z₀(γ) = ∑'_{m ∈ Supp2 γ} exp(-‖m‖₂² / (2β))`. -/
def plaqPolyAct0 (L : Fin 4 → ℕ) (β : ℝ) (γ : PlaqPolymer L) : ℝ :=
  ∑' m : Supp2 γ, Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β)))

/-- Cosine-weighted plaquette polymer activity for the 't Hooft loop `⟨V_{α, f}⟩`. -/
def plaqPolyActCos (L : Fin 4 → ℕ) (β α : ℝ) (f : BCochain ℝ L 2) (γ : PlaqPolymer L) : ℝ :=
  ∑' m : Supp2 γ, Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β))) *
    Real.cos (2 * Real.pi * α * bDot ℝ (fun p => (m.1 p : ℝ)) f)

lemma summable_supp2_weight (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (γ : PlaqPolymer L) :
    Summable (fun m : Supp2 γ => Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β)))) :=
  (summable_dual_m_weight L hβ).comp_injective Subtype.val_injective

lemma plaqPolyAct0_nonneg (L : Fin 4 → ℕ) (β : ℝ) (γ : PlaqPolymer L) :
    0 ≤ plaqPolyAct0 L β γ :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

lemma abs_plaqPolyActCos_le (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (α : ℝ) (f : BCochain ℝ L 2)
    (γ : PlaqPolymer L) : |plaqPolyActCos L β α f γ| ≤ plaqPolyAct0 L β γ := by
  have hS := summable_supp2_weight L hβ γ
  have hB : ∀ m : Supp2 γ,
      ‖Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β))) *
        Real.cos (2 * Real.pi * α * bDot ℝ (fun p => (m.1 p : ℝ)) f)‖ ≤
      Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β))) := fun m => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  exact (norm_tsum_le_tsum_norm (hS.of_nonneg_of_le (fun _ => norm_nonneg _) hB)).trans
    ((hS.of_nonneg_of_le (fun _ => norm_nonneg _) hB).tsum_le_tsum hB hS)

private lemma sum_finset_eq_tsum_subtype' {α : Type*} [DecidableEq α] {P : α → Prop}
    (S : Finset α) (hS : ∀ x, x ∈ S ↔ P x) (F : α → ℂ) :
    (∑ x ∈ S, F x) = ∑' x : { x : α // P x }, F x.1 := by
  let eqC : ↥S ≃ { x : α // P x } :=
    ⟨fun x => ⟨x.1, (hS x.1).mp x.2⟩, fun x => ⟨x.1, (hS x.1).mpr x.2⟩, fun _ => rfl, fun _ => rfl⟩
  let sC : Finset { x : α // P x } := S.attach.map ⟨eqC, eqC.injective⟩
  have hAll : ∀ x : { x : α // P x }, x ∈ sC := fun x =>
    Finset.mem_map.mpr ⟨eqC.symm x, Finset.mem_attach _ _, eqC.apply_symm_apply x⟩
  rw [tsum_eq_sum (s := sC) (fun x h => absurd (hAll x) h), Finset.sum_map]
  exact (Finset.sum_attach S F).symm

/-- Exact polymer factorization of the cosine-weighted cold-BC dual closed 2-form sum. -/
theorem dual_m_cos_eq_polymerZR (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (f : BCochain ℝ L 2) :
    (∑' m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 },
        Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β))) *
          Real.cos (2 * Real.pi * α * bDot ℝ (fun p => (m.1 p : ℝ)) f)) =
      polymerZR incompat2 (plaqPolyActCos L β α f) Finset.univ := by
  let K2 := { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 }
  let wC (m : K2) : ℂ := (Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β))) : ℂ) *
    Complex.exp (Complex.I * ((2 * Real.pi * α * bDot ℝ (fun p => (m.1 p : ℝ)) f : ℝ) : ℂ))
  have hSumWC : Summable wC := by
    refine Summable.of_norm (((summable_dual_m_weight L hβ).comp_injective Subtype.val_injective).congr fun m => ?_)
    dsimp only [wC, Function.comp_apply]
    rw [norm_mul, Complex.norm_real, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  let term (γ : PlaqPolymer L) (m : Supp2 γ) : ℂ :=
    (Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β))) : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi * α * bDot ℝ (fun p => (m.1 p : ℝ)) f : ℝ) : ℂ))
  have hTermSum : ∀ γ : PlaqPolymer L, Summable (fun m : Supp2 γ => ‖term γ m‖) := fun γ =>
    (summable_supp2_weight L hβ γ).congr fun m => by
      dsimp only [term]
      rw [norm_mul, Complex.norm_real, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
        mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hActC : ∀ γ : PlaqPolymer L, (plaqPolyActCos L β α f γ : ℂ) = ∑' m : Supp2 γ, term γ m := fun γ => by
    have hOdd : (∑' m : Supp2 γ, term γ m).im = 0 := by
      rw [Complex.im_tsum (Summable.of_norm (hTermSum γ))]
      have hNegEq : (∑' m : Supp2 γ, (term γ m).im) = -(∑' m : Supp2 γ, (term γ m).im) := by
        conv_lhs => rw [← (negSupp2 γ).tsum_eq]
        rw [← tsum_neg]; refine tsum_congr fun m => ?_
        dsimp only [term, negSupp2, Equiv.coe_fn_mk]
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          mul_comm Complex.I, Complex.exp_ofReal_mul_I_im, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
        have hD1 : bDot ℤ (-m.1) (-m.1) = bDot ℤ m.1 m.1 := by unfold bDot; simp
        have hD2 : bDot ℝ (fun p => ((-m.1) p : ℝ)) f = -bDot ℝ (fun p => (m.1 p : ℝ)) f := by
          unfold bDot; simp [Finset.sum_neg_distrib]
        rw [hD1, hD2, show 2 * Real.pi * α * -bDot ℝ (fun p => (m.1 p : ℝ)) f =
            -(2 * Real.pi * α * bDot ℝ (fun p => (m.1 p : ℝ)) f) by ring, Real.sin_neg]; ring
      linarith
    apply Complex.ext
    · rw [Complex.re_tsum (Summable.of_norm (hTermSum γ)), Complex.ofReal_re]; unfold plaqPolyActCos
      refine tsum_congr fun m => ?_
      dsimp only [term]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    · rw [hOdd, Complex.ofReal_im]
  have hC : (polymerZR incompat2 (plaqPolyActCos L β α f) Finset.univ : ℂ) = ∑' m : K2, wC m := by
    unfold polymerZR; rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_prod, hActC, fun Γ : Finset (PlaqPolymer L) =>
      (prod_tsum_dep_complex' Γ term fun γ _ => hTermSum γ).2]
    rw [sum_finset_eq_tsum_subtype' (P := IsCompatible incompat2) _
      (fun Γ => by simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and])
      (fun Γ : Finset (PlaqPolymer L) => ∑' g : (γ : ↥Γ) → Supp2 γ.1, ∏ γ : ↥Γ, term γ.1 (g γ))]
    let eqv := k2DecompEquiv L
    have hFiberProd : ∀ x : Σ Γ : { Γ : Finset (PlaqPolymer L) // IsCompatible incompat2 Γ },
        (γ : Γ.1) → Supp2 γ.1, (∏ γ : x.1.1, term γ.1 (x.2 γ)) = wC (eqv.symm x) := fun ⟨Γ, g⟩ => by
      have hDisj : ∀ (γ₁ γ₂ : Γ.1), γ₁ ≠ γ₂ → ∀ p, (g γ₁).1 p = 0 ∨ (g γ₂).1 p = 0 := fun γ₁ γ₂ hne p => by
        by_contra hBoth; push Not at hBoth
        exact Γ.2 γ₁.1 γ₁.2 γ₂.1 γ₂.2 (fun h => hne (Subtype.ext h))
          ⟨p, ((g γ₁).2.2 p).mp hBoth.1, p, ((g γ₂).2.2 p).mp hBoth.2, boxPlaqAdj_refl p⟩
      have hNorm : bDot ℤ (eqv.symm ⟨Γ, g⟩).1 (eqv.symm ⟨Γ, g⟩).1 = ∑ γ : Γ.1, bDot ℤ (g γ).1 (g γ).1 := by
        unfold bDot; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
        change (∑ γ : Γ.1, (g γ).1 p) * (∑ γ : Γ.1, (g γ).1 p) = ∑ γ : Γ.1, (g γ).1 p * (g γ).1 p
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun γ₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single γ₁]
        · intro γ₂ _ hne; rcases hDisj γ₁ γ₂ hne.symm p with h1 | h2
          · rw [h1, zero_mul]
          · rw [h2, mul_zero]
        · intro h; exact absurd (Finset.mem_univ γ₁) h
      have hDotF : bDot ℝ (fun p => ((eqv.symm ⟨Γ, g⟩).1 p : ℝ)) f =
          ∑ γ : Γ.1, bDot ℝ (fun p => ((g γ).1 p : ℝ)) f := by
        unfold bDot; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
        change ((∑ γ : Γ.1, (g γ).1 p : ℤ) : ℝ) * f p = ∑ γ : Γ.1, ((g γ).1 p : ℝ) * f p
        rw [Int.cast_sum, Finset.sum_mul]
      dsimp only [wC, term]; rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum, ← Complex.exp_sum]
      congr 1
      · congr 2; rw [hNorm, Int.cast_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
      · congr 1; rw [hDotF, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ => by push_cast; ring
    have hSumSig : Summable (fun x : Σ Γ : { Γ : Finset (PlaqPolymer L) // IsCompatible incompat2 Γ },
        (γ : Γ.1) → Supp2 γ.1 => ∏ γ : x.1.1, term γ.1 (x.2 γ)) :=
      (hSumWC.comp_injective eqv.symm.injective).congr fun x => (hFiberProd x).symm
    rw [← hSumSig.tsum_sigma' fun Γ => Summable.of_norm (prod_tsum_dep_complex' Γ.1 term fun γ _ => hTermSum γ).1,
      ← eqv.symm.tsum_eq]
    exact tsum_congr hFiberProd
  have hRe := congrArg Complex.re hC
  rw [Complex.ofReal_re, Complex.re_tsum hSumWC] at hRe
  rw [hRe]; refine tsum_congr fun m => ?_
  dsimp only [wC]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

lemma dualClosed2Z_eq_polymerZR (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) :
    dualClosed2Z L β = polymerZR incompat2 (plaqPolyAct0 L β) Finset.univ := by
  have h := dual_m_cos_eq_polymerZR L hβ 0 0
  have hAct : plaqPolyActCos L β 0 0 = plaqPolyAct0 L β := funext fun γ => by
    unfold plaqPolyActCos plaqPolyAct0; exact tsum_congr fun m => by simp
  rw [hAct] at h
  unfold dualClosed2Z
  rw [← h]; exact tsum_congr fun m => by simp

/-- Exact polymer-partition-function ratio for free-BC `⟨V_{α, f}⟩_{Λ_L, β}` via its cold-BC dual. -/
theorem u1ThooftExpect_eq_polymerZR_ratio (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (f : BCochain ℝ L 2) :
    u1ThooftExpect L β α f =
      polymerZR incompat2 (plaqPolyActCos L β α f) Finset.univ /
        polymerZR incompat2 (plaqPolyAct0 L β) Finset.univ := by
  rw [u1ThooftExpect_eq_dual_m L hβ α f, dual_m_cos_eq_polymerZR L hβ α f,
    dualClosed2Z_eq_polymerZR L hβ]

end PlaqPolymers

end
end SymmetryPhysics.LatticeGauge.U1ThooftDuality
