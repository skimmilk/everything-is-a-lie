/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PointedHomotopyGroups
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.TangentialStructure

/-!
# Sequential Spectra, Suspension Homomorphism, and Stable Homotopy Groups

1. **Sequential spectra (`Spectrum`) and suspension homomorphism (`suspHomotopyHom`):**
   suspending generalized loops along `I^m × I = I^{m+1}` yields a natural homomorphism
   `suspHomotopyHom m x₀ : PointedHomotopyGroup m X x₀ →+ PointedHomotopyGroup (m + 1) (Σ X) *`.
2. **Sequential directed colimits (`SeqColimit`) and stable homotopy groups (`stableHomotopyGroup`):**
   directed colimit `colim_r π_{k + n}(E_n)` with `AddCommGroup` structure, universal property,
   and eventual-bijection isomorphism `SeqColimit.equivOfEventuallyBijective`.
3. **Canonical spectra (`sphereSpectrum`, `mthetaSpectrum`, `moSpectrum`):**
   the sphere spectrum `𝕊`, general tangential Thom spectra `Mθ`, and the unoriented Thom
   spectrum `MO` (`E_k = MO k (2 * k + 2)`).
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped unitInterval Topology Topology.Homotopy
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups

namespace SymmetryPhysics.Topology.GeometricBordism.StableHomotopy

/-! ### 1. Sequential Spectra and Suspension Homomorphism -/

section SpectraAndSuspension

/-- A sequential spectrum: pointed spaces `(space n, base n)` with pointed structure maps
`Σ (space n) → space (n + 1)`. -/
structure Spectrum where
  space : ℕ → Type
  [topSpace : ∀ n, TopologicalSpace (space n)]
  base : ∀ n, space n
  structMap : ∀ n, C(ReducedSuspension (space n) (base n), space (n + 1))
  structMap_base : ∀ n, structMap n (suspBasepoint (base n)) = base (n + 1)

attribute [instance] Spectrum.topSpace

/-- Functorial reduced suspension of a pointed continuous map. -/
def suspMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) : C(ReducedSuspension X x₀, ReducedSuspension Y y₀) where
  toFun := Quotient.lift (fun p : X × I => suspMk y₀ (f p.1) p.2) fun p q h => by
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    · have hbd : ∀ r : X × I, isSuspBoundary x₀ r → suspMk y₀ (f r.1) r.2 = suspBasepoint y₀ :=
        fun r hr => suspMk_eq_basepoint (hr.elim (fun h1 => Or.inl (by rw [h1, hf])) Or.inr)
      rw [hbd p hp, hbd q hq]
  continuous_toFun :=
    (continuous_quotient_mk'.comp ((f.continuous.comp continuous_fst).prodMk continuous_snd)).quotient_lift _

@[simp] lemma suspMap_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) (x : X) (s : I) : suspMap f hf (suspMk x₀ x s) = suspMk y₀ (f x) s := rfl

@[simp] lemma suspMap_base {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) : suspMap f hf (suspBasepoint x₀) = suspBasepoint y₀ :=
  suspMk_eq_basepoint (Or.inl hf)

/-- Suspend a generalized loop `p : Ω^(Fin m) X x₀` to `Ω^(Fin (m + 1)) (Σ X) *`. -/
def suspGenLoop {m : ℕ} {X : Type*} [TopologicalSpace X] {x₀ : X}
    (p : Ω^ (Fin m) X x₀) : Ω^ (Fin (m + 1)) (ReducedSuspension X x₀) (suspBasepoint x₀) :=
  ⟨⟨fun t => suspMk x₀ (p (fun i : Fin m => t i.castSucc)) (t (Fin.last m)),
    continuous_quotient_mk'.comp <|
      (p.1.continuous.comp (continuous_pi fun i : Fin m => continuous_apply i.castSucc)).prodMk
        (continuous_apply (Fin.last m))⟩,
   fun t ⟨j, hj⟩ => Fin.lastCases (fun h => suspMk_eq_basepoint (Or.inr h))
     (fun i hi => suspMk_eq_basepoint (Or.inl (p.2 (fun r : Fin m => t r.castSucc) ⟨i, hi⟩))) j hj⟩

@[simp] lemma suspGenLoop_apply {m : ℕ} {X : Type*} [TopologicalSpace X] {x₀ : X}
    (p : Ω^ (Fin m) X x₀) (t : I^(Fin (m + 1))) :
    suspGenLoop p t = suspMk x₀ (p (fun i : Fin m => t i.castSucc)) (t (Fin.last m)) := rfl

lemma suspGenLoop_const {m : ℕ} {X : Type*} [TopologicalSpace X] (x₀ : X) :
    suspGenLoop (m := m) (GenLoop.const : Ω^ (Fin m) X x₀) = GenLoop.const := by
  ext t; exact suspMk_eq_basepoint (Or.inl rfl)

lemma suspGenLoop_transAt {m : ℕ} {X : Type*} [TopologicalSpace X] {x₀ : X}
    (i : Fin m) (p q : Ω^ (Fin m) X x₀) :
    suspGenLoop (GenLoop.transAt i p q) = GenLoop.transAt i.castSucc (suspGenLoop p) (suspGenLoop q) := by
  ext t
  have hne : Fin.last m ≠ i.castSucc := Fin.ne_of_gt i.castSucc_lt_last
  have hupd : ∀ s : I, (fun r : Fin m => Function.update t i.castSucc s r.castSucc) =
      Function.update (fun r : Fin m => t r.castSucc) i s := fun s => funext fun r => by
    by_cases h : r = i; · subst h; simp
    · simp [h]
  change suspMk x₀ (if (t i.castSucc : ℝ) ≤ 1 / 2 then
      p (Function.update (fun r : Fin m => t r.castSucc) i (Set.projIcc 0 1 zero_le_one (2 * (t i.castSucc : ℝ))))
    else q (Function.update (fun r : Fin m => t r.castSucc) i (Set.projIcc 0 1 zero_le_one (2 * (t i.castSucc : ℝ) - 1))))
    (t (Fin.last m)) =
    if (t i.castSucc : ℝ) ≤ 1 / 2 then
      suspGenLoop p (Function.update t i.castSucc (Set.projIcc 0 1 zero_le_one (2 * (t i.castSucc : ℝ))))
    else suspGenLoop q (Function.update t i.castSucc (Set.projIcc 0 1 zero_le_one (2 * (t i.castSucc : ℝ) - 1)))
  split_ifs <;> simp [suspGenLoop_apply, hupd, hne]

/-- Induced suspension map `π_ m X x₀ → π_ (m + 1) (Σ X) *`. -/
def suspHomotopyMap (m : ℕ) {X : Type*} [TopologicalSpace X] (x₀ : X) :
    π_ m X x₀ → π_ (m + 1) (ReducedSuspension X x₀) (suspBasepoint x₀) :=
  Quotient.lift (fun p => Quotient.mk _ (suspGenLoop p)) fun p q ⟨H⟩ => Quotient.sound
    ⟨{ toFun := fun st => suspMk x₀ (H (st.1, fun i : Fin m => st.2 i.castSucc)) (st.2 (Fin.last m))
       continuous_toFun := continuous_quotient_mk'.comp <|
         (H.continuous.comp (continuous_fst.prodMk
           (continuous_pi fun i : Fin m => (continuous_apply i.castSucc).comp continuous_snd))).prodMk
           ((continuous_apply (Fin.last m)).comp continuous_snd)
       map_zero_left := fun t => by simp [H.apply_zero]
       map_one_left := fun t => by simp [H.apply_one]
       prop' := fun s t ⟨j, hj⟩ => by
         change suspMk x₀ (H (s, fun r : Fin m => t r.castSucc)) (t (Fin.last m)) =
           suspMk x₀ (p (fun r : Fin m => t r.castSucc)) (t (Fin.last m))
         refine Fin.lastCases (fun h => by rw [suspMk_eq_basepoint (Or.inr h), suspMk_eq_basepoint (Or.inr h)])
           (fun i hi => by
             have hbd : (fun r : Fin m => t r.castSucc) ∈ Cube.boundary (Fin m) := ⟨i, hi⟩
             exact (suspMk_eq_basepoint (Or.inl ((H.eq_fst s hbd).trans (p.2 _ hbd)))).trans
               (suspMk_eq_basepoint (Or.inl (p.2 _ hbd))).symm) j hj }⟩

@[simp] lemma suspHomotopyMap_mk (m : ℕ) {X : Type*} [TopologicalSpace X] (x₀ : X)
    (p : Ω^ (Fin m) X x₀) : suspHomotopyMap m x₀ ⟦p⟧ = ⟦suspGenLoop p⟧ := rfl

/-- **Suspension homomorphism:** `PointedHomotopyGroup m X x₀ →+ PointedHomotopyGroup (m + 1) (Σ X) *`. -/
def suspHomotopyHom (m : ℕ) [Nonempty (Fin m)] {X : Type*} [TopologicalSpace X] (x₀ : X) :
    PointedHomotopyGroup m X x₀ →+
      PointedHomotopyGroup (m + 1) (ReducedSuspension X x₀) (suspBasepoint x₀) :=
  MonoidHom.toAdditive
    { toFun := suspHomotopyMap m x₀
      map_one' := by
        change Quotient.mk _ (suspGenLoop (GenLoop.const : Ω^ (Fin m) X x₀)) = Quotient.mk _ GenLoop.const
        rw [suspGenLoop_const]
      map_mul' := fun a b => Quotient.inductionOn₂ a b fun p q => by
        let i : Fin m := Classical.arbitrary (Fin m)
        have hL : ((· * ·) : π_ m X x₀ → π_ m X x₀ → π_ m X x₀) ⟦p⟧ ⟦q⟧ = ⟦GenLoop.transAt i q p⟧ :=
          HomotopyGroup.mul_spec (i := i)
        have hR : ((· * ·) : π_ (m + 1) (ReducedSuspension X x₀) (suspBasepoint x₀) → _ → _)
            ⟦suspGenLoop p⟧ ⟦suspGenLoop q⟧ = ⟦GenLoop.transAt i.castSucc (suspGenLoop q) (suspGenLoop p)⟧ :=
          HomotopyGroup.mul_spec (i := i.castSucc)
        change suspHomotopyMap m x₀ (((· * ·) : π_ m X x₀ → π_ m X x₀ → π_ m X x₀) ⟦p⟧ ⟦q⟧) =
          ((· * ·) : π_ (m + 1) (ReducedSuspension X x₀) (suspBasepoint x₀) → _ → _)
            (suspHomotopyMap m x₀ ⟦p⟧) (suspHomotopyMap m x₀ ⟦q⟧)
        rw [hL, suspHomotopyMap_mk, suspHomotopyMap_mk, suspHomotopyMap_mk, hR, suspGenLoop_transAt] }

/-- Naturality of `suspHomotopyHom` with respect to pointed continuous maps. -/
theorem suspHomotopyHom_natural (m : ℕ) [Nonempty (Fin m)]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) (a : PointedHomotopyGroup m X x₀) :
    inducedAddHom (m + 1) (suspMap f hf) (suspMap_base f hf) (suspHomotopyHom m x₀ a) =
      suspHomotopyHom m y₀ (inducedAddHom m f hf a) := by
  rcases a with a; refine Quotient.inductionOn a fun _ => rfl

end SpectraAndSuspension

/-! ### 2. Sequential Directed Colimits and Stable Homotopy Groups -/

section SeqColimit

variable {G : ℕ → Type} [∀ r, AddCommGroup (G r)] (step : ∀ r, G r →+ G (r + 1))

/-- Iterated transition homomorphism `G r →+ G s` for `r ≤ s`. -/
def iterStep : ∀ {r s : ℕ}, r ≤ s → G r →+ G s
  | r, s, h =>
    if heq : r = s then heq ▸ AddMonoidHom.id (G r)
    else match s with
      | 0 => absurd (Nat.le_zero.mp h) heq
      | s' + 1 => (step s').comp (iterStep (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)))

@[simp] lemma iterStep_refl (r : ℕ) (x : G r) : iterStep step (le_refl r) x = x := by simp [iterStep]

lemma iterStep_succ {r s : ℕ} (h : r ≤ s) (x : G r) :
    iterStep step (Nat.le_succ_of_le h) x = step s (iterStep step h x) := by
  have hne : r ≠ s + 1 := by omega
  conv_lhs => unfold iterStep
  simp [hne]

lemma iterStep_comp {r s t : ℕ} (h₁ : r ≤ s) (h₂ : s ≤ t) (x : G r) :
    iterStep step h₂ (iterStep step h₁ x) = iterStep step (h₁.trans h₂) x := by
  induction t with
  | zero => cases Nat.le_zero.mp h₂; cases Nat.le_zero.mp h₁; simp
  | succ t' ih =>
    rcases eq_or_lt_of_le h₂ with rfl | hlt
    · simp
    · rw [iterStep_succ step (Nat.le_of_lt_succ hlt), ih (Nat.le_of_lt_succ hlt),
        ← iterStep_succ step (h₁.trans (Nat.le_of_lt_succ hlt))]

/-- Equivalence relation defining the sequential directed colimit of `(G, step)`. -/
def seqRel (a b : Σ r : ℕ, G r) : Prop :=
  ∃ m, ∃ (h₁ : a.1 ≤ m) (h₂ : b.1 ≤ m), iterStep step h₁ a.2 = iterStep step h₂ b.2

/-- Setoid of `(Σ r, G r)` modulo `seqRel step`. -/
def seqSetoid : Setoid (Σ r : ℕ, G r) where
  r := seqRel step
  iseqv :=
    ⟨fun a => ⟨a.1, le_rfl, le_rfl, rfl⟩,
     fun ⟨m, h₁, h₂, hm⟩ => ⟨m, h₂, h₁, hm.symm⟩,
     fun ⟨m₁, h₁, h₂, hm₁⟩ ⟨m₂, h₃, h₄, hm₂⟩ =>
      ⟨max m₁ m₂, h₁.trans (le_max_left _ _), h₄.trans (le_max_right _ _), by
        rw [← iterStep_comp step h₁ (le_max_left m₁ m₂), hm₁, iterStep_comp step h₂ (le_max_left m₁ m₂),
            ← iterStep_comp step h₃ (le_max_right m₁ m₂), hm₂, iterStep_comp step h₄ (le_max_right m₁ m₂)]⟩⟩

/-- Sequential directed colimit `colim_r G r` along `step : ∀ r, G r →+ G (r + 1)`. -/
def SeqColimit : Type := Quotient (seqSetoid step)

/-- Canonical cocone map `G r → SeqColimit step`. -/
def SeqColimit.mk (r : ℕ) (x : G r) : SeqColimit step := Quotient.mk (seqSetoid step) ⟨r, x⟩

lemma SeqColimit.sound {r₁ r₂ : ℕ} {x₁ : G r₁} {x₂ : G r₂} {m : ℕ}
    (h₁ : r₁ ≤ m) (h₂ : r₂ ≤ m) (h : iterStep step h₁ x₁ = iterStep step h₂ x₂) :
    SeqColimit.mk step r₁ x₁ = SeqColimit.mk step r₂ x₂ := Quotient.sound ⟨m, h₁, h₂, h⟩

lemma SeqColimit.mk_step (r : ℕ) (x : G r) :
    SeqColimit.mk step (r + 1) (step r x) = SeqColimit.mk step r x :=
  SeqColimit.sound step le_rfl (Nat.le_succ r) (by rw [iterStep_refl, iterStep_succ step le_rfl, iterStep_refl])

instance instZeroSeqColimit : Zero (SeqColimit step) := ⟨SeqColimit.mk step 0 0⟩

instance instAddSeqColimit : Add (SeqColimit step) :=
  ⟨Quotient.lift₂
    (fun a b => SeqColimit.mk step (max a.1 b.1)
      (iterStep step (le_max_left a.1 b.1) a.2 + iterStep step (le_max_right a.1 b.1) b.2))
    fun a₁ b₁ a₂ b₂ ⟨m₁, ha₁, ha₂, hma⟩ ⟨m₂, hb₁, hb₂, hmb⟩ => by
      let M := max (max a₁.1 b₁.1) (max (max a₂.1 b₂.1) (max m₁ m₂))
      refine SeqColimit.sound step (m := M) (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) ?_
      have hm1 : m₁ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hm2 : m₂ ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      rw [map_add, map_add, iterStep_comp, iterStep_comp, iterStep_comp, iterStep_comp,
        ← iterStep_comp step ha₁ hm1, hma, iterStep_comp step ha₂ hm1,
        ← iterStep_comp step hb₁ hm2, hmb, iterStep_comp step hb₂ hm2]⟩

instance instNegSeqColimit : Neg (SeqColimit step) :=
  ⟨Quotient.lift (fun a => SeqColimit.mk step a.1 (-a.2)) fun _ _ ⟨m, h₁, h₂, hm⟩ =>
    SeqColimit.sound step h₁ h₂ (by rw [map_neg, map_neg, hm])⟩

/-- `AddCommGroup` structure on `SeqColimit step`. -/
instance instAddCommGroupSeqColimit : AddCommGroup (SeqColimit step) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := Quotient.inductionOn₃ a b c fun ⟨r₁, _⟩ ⟨r₂, _⟩ ⟨r₃, _⟩ =>
    SeqColimit.sound step le_rfl (by omega : max r₁ (max r₂ r₃) ≤ max (max r₁ r₂) r₃)
      (by simp only [map_add, iterStep_comp, add_assoc])
  zero_add a := Quotient.inductionOn a fun ⟨r, _⟩ =>
    SeqColimit.sound step (by omega : max 0 r ≤ r) le_rfl (by simp [iterStep_comp])
  add_zero a := Quotient.inductionOn a fun ⟨r, _⟩ =>
    SeqColimit.sound step (by omega : max r 0 ≤ r) le_rfl (by simp [iterStep_comp])
  neg_add_cancel a := Quotient.inductionOn a fun ⟨r, _⟩ =>
    SeqColimit.sound step (by omega : max r r ≤ r) (Nat.zero_le r) (by simp)
  add_comm a b := Quotient.inductionOn₂ a b fun ⟨r₁, _⟩ ⟨r₂, _⟩ =>
    SeqColimit.sound step (by omega : max r₁ r₂ ≤ max r₂ r₁) le_rfl (by simp [map_add, iterStep_comp, add_comm])

/-- Cocone homomorphism `G r →+ SeqColimit step`. -/
def SeqColimit.of (r : ℕ) : G r →+ SeqColimit step where
  toFun := SeqColimit.mk step r
  map_zero' := SeqColimit.sound step le_rfl (Nat.zero_le r) (by simp)
  map_add' _ _ := SeqColimit.sound step (by omega : r ≤ max r r) le_rfl (by simp)

@[simp] lemma SeqColimit.of_step (r : ℕ) (x : G r) :
    SeqColimit.of step (r + 1) (step r x) = SeqColimit.of step r x := SeqColimit.mk_step step r x

private lemma cocone_iterStep {H : Type*} [AddCommGroup H] (φ : ∀ r, G r →+ H)
    (hcompat : ∀ r x, φ (r + 1) (step r x) = φ r x) {r s : ℕ} (h : r ≤ s) (x : G r) :
    φ s (iterStep step h x) = φ r x := by
  induction s with
  | zero => cases Nat.le_zero.mp h; simp
  | succ s' ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · rw [iterStep_succ step (Nat.le_of_lt_succ hlt), hcompat, ih (Nat.le_of_lt_succ hlt)]

/-- Universal property of `SeqColimit step`. -/
def SeqColimit.lift {H : Type*} [AddCommGroup H] (φ : ∀ r, G r →+ H)
    (hcompat : ∀ r x, φ (r + 1) (step r x) = φ r x) : SeqColimit step →+ H where
  toFun := Quotient.lift (fun a => φ a.1 a.2) fun a b ⟨_, h₁, h₂, hm⟩ => by
    rw [← cocone_iterStep step φ hcompat h₁ a.2, hm, cocone_iterStep step φ hcompat h₂ b.2]
  map_zero' := map_zero (φ 0)
  map_add' a b := Quotient.inductionOn₂ a b fun ⟨r₁, x₁⟩ ⟨r₂, x₂⟩ => by
    change φ (max r₁ r₂) (iterStep step (le_max_left r₁ r₂) x₁ + iterStep step (le_max_right r₁ r₂) x₂) =
      φ r₁ x₁ + φ r₂ x₂
    rw [map_add, cocone_iterStep step φ hcompat, cocone_iterStep step φ hcompat]

@[simp] lemma SeqColimit.lift_of {H : Type*} [AddCommGroup H] (φ : ∀ r, G r →+ H)
    (hcompat : ∀ r x, φ (r + 1) (step r x) = φ r x) (r : ℕ) (x : G r) :
    SeqColimit.lift step φ hcompat (SeqColimit.of step r x) = φ r x := rfl

private lemma iterStep_bijective_of_ge {r₀ r s : ℕ} (hr₀ : r₀ ≤ r) (h : r ≤ s)
    (hbij : ∀ j, r₀ ≤ j → Function.Bijective (step j)) : Function.Bijective (iterStep step h) := by
  induction s with
  | zero => cases Nat.le_zero.mp h; exact ⟨fun _ _ hxy => by simpa using hxy, fun y => ⟨y, by simp⟩⟩
  | succ s' ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact ⟨fun _ _ hxy => by simpa using hxy, fun y => ⟨y, by simp⟩⟩
    · have hs' : r ≤ s' := Nat.le_of_lt_succ hlt
      rw [show (iterStep step h : G r → G (s' + 1)) = step s' ∘ iterStep step hs' from funext (iterStep_succ step hs')]
      exact (hbij s' (hr₀.trans hs')).comp (ih hs')

/-- If `step j` is bijective for all `j ≥ r₀`, then `SeqColimit.of step r` is bijective for `r ≥ r₀`. -/
theorem SeqColimit.of_bijective_of_eventually_bijective {r₀ r : ℕ} (hr : r₀ ≤ r)
    (hbij : ∀ j, r₀ ≤ j → Function.Bijective (step j)) : Function.Bijective (SeqColimit.of step r) := by
  refine ⟨fun _ _ hxy => ?_, fun c => Quotient.inductionOn c fun ⟨r', y⟩ => ?_⟩
  · rcases Quotient.exact hxy with ⟨_, h₁, _, hm⟩; exact (iterStep_bijective_of_ge step hr h₁ hbij).1 hm
  · obtain ⟨x, hx⟩ := (iterStep_bijective_of_ge step hr (le_max_left r r') hbij).2
      (iterStep step (le_max_right r r') y)
    exact ⟨x, SeqColimit.sound step (le_max_left r r') (le_max_right r r') hx⟩

/-- Explicit `AddEquiv` `G r ≃+ SeqColimit step` when `step j` is bijective for all `j ≥ r₀`. -/
def SeqColimit.equivOfEventuallyBijective {r₀ r : ℕ} (hr : r₀ ≤ r)
    (hbij : ∀ j, r₀ ≤ j → Function.Bijective (step j)) : G r ≃+ SeqColimit step :=
  AddEquiv.ofBijective (SeqColimit.of step r) (SeqColimit.of_bijective_of_eventually_bijective step hr hbij)

end SeqColimit

/-! ### 3. Stable Homotopy Groups `stableHomotopyGroup E k` -/

section StableGroups

/-- Starting spectrum index for degree `k : ℤ`, chosen so that `k + stableShift k ≥ 2`. -/
def stableShift (k : ℤ) : ℕ := (2 - k).toNat

/-- Starting homotopy degree for `k : ℤ`: always `≥ 2`, with `(stableDeg k : ℤ) - stableShift k = k`. -/
def stableDeg (k : ℤ) : ℕ := (k + (stableShift k : ℤ)).toNat

lemma two_le_stableDeg (k : ℤ) : 2 ≤ stableDeg k := by dsimp [stableDeg, stableShift]; omega

lemma stableDeg_sub_stableShift (k : ℤ) : (stableDeg k : ℤ) - (stableShift k : ℤ) = k := by
  dsimp [stableDeg, stableShift]; omega

lemma stableDeg_nat_eq (n : ℕ) : stableDeg (n : ℤ) = n + stableShift (n : ℤ) := by
  dsimp [stableDeg, stableShift]; omega

/-- Level-`r` homotopy group `π_{stableDeg k + r}(E_{stableShift k + r})` in `π_k^s(E)`. -/
abbrev spectrumLevelGroup (E : Spectrum) (k : ℤ) (r : ℕ) : Type :=
  PointedHomotopyGroup (stableDeg k + r) (E.space (stableShift k + r)) (E.base (stableShift k + r))

instance instAddCommGroupSpectrumLevel (E : Spectrum) (k : ℤ) (r : ℕ) :
    AddCommGroup (spectrumLevelGroup E k r) :=
  pointedHomotopyGroupAddCommGroup (by have := two_le_stableDeg k; omega) _ _

/-- Directed-system step map `π_{deg + r}(E_{shift + r}) →+ π_{deg + r + 1}(E_{shift + r + 1})`. -/
def spectrumStepHom (E : Spectrum) (k : ℤ) (r : ℕ) :
    spectrumLevelGroup E k r →+ spectrumLevelGroup E k (r + 1) :=
  haveI : Nonempty (Fin (stableDeg k + r)) := fin_nonempty_of_one_le (by have := two_le_stableDeg k; omega)
  (inducedAddHom (stableDeg k + r + 1) (E.structMap (stableShift k + r))
    (E.structMap_base (stableShift k + r))).comp
    (suspHomotopyHom (stableDeg k + r) (E.base (stableShift k + r)))

/-- The `k`-th stable homotopy group `π_k^s(E) = colim_r π_{k + n}(E_n)` (`k : ℤ`) of a spectrum. -/
def stableHomotopyGroup (E : Spectrum) (k : ℤ) : Type := SeqColimit (spectrumStepHom E k)

instance instAddCommGroupStableHomotopyGroup (E : Spectrum) (k : ℤ) :
    AddCommGroup (stableHomotopyGroup E k) := instAddCommGroupSeqColimit (spectrumStepHom E k)

/-- Canonical map `π_{stableDeg k + r}(E_{stableShift k + r}) →+ stableHomotopyGroup E k`. -/
def stableHomotopyGroupOf (E : Spectrum) (k : ℤ) (r : ℕ) :
    spectrumLevelGroup E k r →+ stableHomotopyGroup E k := SeqColimit.of (spectrumStepHom E k) r

@[simp] lemma stableHomotopyGroupOf_step (E : Spectrum) (k : ℤ) (r : ℕ)
    (x : spectrumLevelGroup E k r) :
    stableHomotopyGroupOf E k (r + 1) (spectrumStepHom E k r x) = stableHomotopyGroupOf E k r x :=
  SeqColimit.of_step (spectrumStepHom E k) r x

end StableGroups

/-! ### 4. Canonical Spectra: `sphereSpectrum`, `mthetaSpectrum`, and `moSpectrum` -/

section CanonicalSpectra

/-- Linear isometry identifying `WithLp 2 (ℝ^n × ℝ)` with `ℝ^{n+1}` via `Fin.snoc`. -/
def snocLinearIsometryEquiv (n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun p := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
    (Fin.snoc (fun i : Fin n => (@WithLp.ofLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) p).1 i)
      (@WithLp.ofLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) p).2)
  invFun w := WithLp.toLp 2
    ((EuclideanSpace.equiv (Fin n) ℝ).symm (fun i : Fin n => w i.castSucc), w (Fin.last n))
  map_add' _ _ := PiLp.ext fun i => Fin.lastCases (by simp) (fun _ => by simp) i
  map_smul' _ _ := PiLp.ext fun i => Fin.lastCases (by simp) (fun _ => by simp) i
  left_inv p := congrArg (WithLp.toLp 2) (Prod.ext (PiLp.ext fun _ => by simp) (by simp))
  right_inv w := PiLp.ext fun i => Fin.lastCases (by simp) (fun _ => by simp) i
  norm_map' p := by
    let pair := @WithLp.ofLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) p
    let w : EuclideanSpace ℝ (Fin (n + 1)) := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
      (Fin.snoc (fun i : Fin n => pair.1 i) pair.2)
    change ‖w‖ = ‖p‖
    have hsq : ‖w‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, WithLp.prod_norm_eq_of_L2,
        Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq]; simp [w, pair]
    nlinarith [norm_nonneg p, norm_nonneg w]

/-- Suspension homeomorphism `Σ (SmoothSphere n) ≃ₜ SmoothSphere (n + 1)` preserving basepoints. -/
def suspSphereHomeomorph (n : ℕ) :
    ReducedSuspension (SmoothSphere n) (smoothSphereBasepoint n) ≃ₜ SmoothSphere (n + 1) := by
  let eSph := thomTrivialPointHomeomorph n
  let eSusp : ReducedSuspension (SmoothSphere n) (smoothSphereBasepoint n) ≃ₜ
      ReducedSuspension (ThomSpace (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))))
        (thomBasepoint (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n)))) :=
    { toFun := suspMap ⟨eSph.symm, eSph.symm.continuous⟩
        (eSph.symm_apply_apply (thomBasepoint (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n)))))
      invFun := suspMap ⟨eSph, eSph.continuous⟩ rfl
      left_inv := fun z => Quotient.inductionOn z fun ⟨x, s⟩ =>
        congrArg (fun y => suspMk (smoothSphereBasepoint n) y s) (eSph.apply_symm_apply x)
      right_inv := fun z => Quotient.inductionOn z fun ⟨x, s⟩ =>
        congrArg (fun y => suspMk (thomBasepoint _ _) y s) (eSph.symm_apply_apply x)
      continuous_toFun := (suspMap _ _).continuous
      continuous_invFun := (suspMap _ _).continuous }
  have hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))) => ‖p.2‖) :=
    continuous_norm.comp (continuous_snd.comp (Bundle.Trivial.homeomorphProd PUnit.{1} _).continuous)
  let eLp := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  let eTot : Bundle.TotalSpace (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))
      (fun b => WithLp 2 (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n)) b × Bundle.Trivial PUnit.{1} ℝ b)) ≃ₜ
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin (n + 1)))) :=
    { toFun := fun p => Bundle.TotalSpace.mk PUnit.unit
        (snocLinearIsometryEquiv n (eLp.symm (@WithLp.ofLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) p.2)))
      invFun := fun q => Bundle.TotalSpace.mk' (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))
        PUnit.unit ((snocLinearIsometryEquiv n).symm q.2)
      left_inv := fun ⟨⟨⟩, v⟩ => Bundle.TotalSpace.ext rfl (heq_of_eq ((snocLinearIsometryEquiv n).symm_apply_apply v))
      right_inv := fun ⟨⟨⟩, w⟩ => Bundle.TotalSpace.ext rfl (heq_of_eq ((snocLinearIsometryEquiv n).apply_symm_apply w))
      continuous_toFun := by
        have h1 := (FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))) ℝ (Bundle.Trivial PUnit.{1} ℝ)).continuous.comp
          withLpProdTotalHomeomorph.continuous
        have ha := (Bundle.Trivial.homeomorphProd PUnit.{1} (EuclideanSpace ℝ (Fin n))).continuous.comp
          (continuous_fst.comp h1)
        have hb := (Bundle.Trivial.homeomorphProd PUnit.{1} ℝ).continuous.comp (continuous_snd.comp h1)
        exact (Bundle.Trivial.homeomorphProd PUnit.{1} _).symm.continuous.comp
          (continuous_const.prodMk ((snocLinearIsometryEquiv n).continuous.comp
            (eLp.symm.continuous.comp ((continuous_snd.comp ha).prodMk (continuous_snd.comp hb)))))
      continuous_invFun := by
        rw [withLpProdTotalHomeomorph.isInducing.continuous_iff,
          (FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))) ℝ (Bundle.Trivial PUnit.{1} ℝ)).continuous_iff]
        have hw := eLp.continuous.comp ((snocLinearIsometryEquiv n).symm.continuous.comp
          (continuous_snd.comp (Bundle.Trivial.homeomorphProd PUnit.{1} (EuclideanSpace ℝ (Fin (n + 1)))).continuous))
        exact ((Bundle.Trivial.homeomorphProd PUnit.{1} _).symm.continuous.comp
            (continuous_const.prodMk (continuous_fst.comp hw))).prodMk
          ((Bundle.Trivial.homeomorphProd PUnit.{1} _).symm.continuous.comp
            (continuous_const.prodMk (continuous_snd.comp hw))) }
  exact eSusp.trans ((thomEuclideanDirectSumRealHomeomorph hnorm).symm.trans
    ((thomHomeomorphOfTotalHomeo eTot fun p => (snocLinearIsometryEquiv n).norm_map p.2).trans
      (thomTrivialPointHomeomorph (n + 1))))

/-- **The sphere spectrum `𝕊`** with `E_n = SmoothSphere n` and structure homeomorphisms `Σ S^n ≃ₜ S^{n+1}`. -/
def sphereSpectrum : Spectrum where
  space := SmoothSphere
  base := smoothSphereBasepoint
  structMap n := ⟨suspSphereHomeomorph n, (suspSphereHomeomorph n).continuous⟩
  structMap_base n := ((suspSphereHomeomorph n).toEquiv.eq_symm_apply).mp <| by
    change suspBasepoint (smoothSphereBasepoint n) = (suspSphereHomeomorph n).symm (smoothSphereBasepoint (n + 1))
    dsimp only [suspSphereHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_symm]
    change suspBasepoint (smoothSphereBasepoint n) =
      suspMap ⟨thomTrivialPointHomeomorph n, (thomTrivialPointHomeomorph n).continuous⟩ rfl
        ((thomEuclideanDirectSumRealHomeomorph _)
          ((thomHomeomorphOfTotalHomeo _ _).symm
            ((thomTrivialPointHomeomorph (n + 1)).symm (smoothSphereBasepoint (n + 1)))))
    rw [show (thomTrivialPointHomeomorph (n + 1)).symm (smoothSphereBasepoint (n + 1)) =
        thomBasepoint (EuclideanSpace ℝ (Fin (n + 1))) (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin (n + 1)))) from
      (thomTrivialPointHomeomorph (n + 1)).symm_apply_apply
        (thomBasepoint (EuclideanSpace ℝ (Fin (n + 1))) (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin (n + 1)))))]
    rfl

private lemma sum_fin_pad {N M : ℕ} (hNM : N ≤ M) (f : Fin M → ℝ) (hzero : ∀ r : Fin M, ¬ r.1 < N → f r = 0) :
    ∑ r : Fin M, f r = ∑ r : Fin N, f ⟨r.1, lt_of_lt_of_le r.2 hNM⟩ := by
  let e : Fin (N + (M - N)) ≃ Fin M := finCongr (Nat.add_sub_of_le hNM)
  rw [← e.sum_comp, Fin.sum_univ_add]
  have h1 : (∑ r : Fin N, f (e (Fin.castAdd (M - N) r))) = ∑ r : Fin N, f ⟨r.1, lt_of_lt_of_le r.2 hNM⟩ :=
    Finset.sum_congr rfl fun r _ => congrArg f (Fin.ext rfl)
  have h2 : (∑ r : Fin (M - N), f (e (Fin.natAdd N r))) = 0 := Finset.sum_eq_zero fun r _ => hzero _ (by simp [e])
  rw [h1, h2, add_zero]

/-- Zero-padding embedding `Gr_k(ℝ^N) → Gr_k(ℝ^M)` (`N ≤ M`). -/
def padGr {k N M : ℕ} (hNM : N ≤ M) : C(Grassmannian k N, Grassmannian k M) where
  toFun P :=
    let Q : Matrix (Fin M) (Fin M) ℝ := fun i j =>
      if hi : i.1 < N then if hj : j.1 < N then P.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0
    ⟨Q, ⟨by ext i j; change Q j i = Q i j; simp only [Q]; split_ifs with hj hi
            · exact congrFun (congrFun P.2.1 ⟨i.1, hi⟩) ⟨j.1, hj⟩
            all_goals rfl,
     by ext i j; rw [Matrix.mul_apply]
        by_cases hi : i.1 < N <;> by_cases hj : j.1 < N
        · rw [sum_fin_pad hNM _ fun r hr => by simp [Q, hr]]
          have hsum : (∑ r : Fin N, Q i ⟨r.1, lt_of_lt_of_le r.2 hNM⟩ * Q ⟨r.1, lt_of_lt_of_le r.2 hNM⟩ j) =
              (P.1 * P.1) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := Finset.sum_congr rfl fun r _ => by simp [Q, hi, hj, r.2]
          rw [hsum, P.2.2.1]; simp [Q, hi, hj]
        · simp only [Q, dif_pos hi, dif_neg hj]; exact Finset.sum_eq_zero fun r _ => by split_ifs <;> simp
        all_goals (simp only [Q, dif_neg hi]; exact Finset.sum_eq_zero fun r _ => by simp),
     by change ∑ i : Fin M, Q i i = k; rw [sum_fin_pad hNM _ fun r hr => by simp [Q, hr]]
        exact (Finset.sum_congr rfl fun r _ => by simp [Q, r.2]).trans P.2.2.2⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
    split_ifs with hi hj
    · exact (continuous_apply ⟨j.1, hj⟩).comp ((continuous_apply ⟨i.1, hi⟩).comp continuous_grassmannian_val)
    all_goals exact continuous_const

@[simp] lemma padGr_apply {k N M : ℕ} (hNM : N ≤ M) (P : Grassmannian k N) (i j : Fin M) :
    (padGr hNM P).1 i j = if hi : i.1 < N then if hj : j.1 < N then P.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0 := rfl

/-- Zero-padding of vectors `ℝ^N → ℝ^M` (`N ≤ M`). -/
def padEuclid {N M : ℕ} (_hNM : N ≤ M) (v : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin M) :=
  (EuclideanSpace.equiv (Fin M) ℝ).symm fun i => if h : i.1 < N then v ⟨i.1, h⟩ else 0

@[simp] lemma padEuclid_apply {N M : ℕ} (hNM : N ≤ M) (v : EuclideanSpace ℝ (Fin N)) (i : Fin M) :
    padEuclid hNM v i = if h : i.1 < N then v ⟨i.1, h⟩ else 0 := rfl

lemma norm_padEuclid {N M : ℕ} (hNM : N ≤ M) (v : EuclideanSpace ℝ (Fin N)) : ‖padEuclid hNM v‖ = ‖v‖ := by
  have hsq : ‖padEuclid hNM v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_fin_pad hNM _ fun r hr => by simp [hr]]
    exact Finset.sum_congr rfl fun r _ => by simp [r.2]
  nlinarith [norm_nonneg (padEuclid hNM v), norm_nonneg v]

lemma padGr_mulVec_padEuclid {k N M : ℕ} (hNM : N ≤ M) (P : Grassmannian k N)
    (v : EuclideanSpace ℝ (Fin N)) (hv : P.1 *ᵥ v = v) :
    (padGr hNM P).1 *ᵥ padEuclid hNM v = padEuclid hNM v := by
  funext i; rw [Matrix.mulVec, dotProduct]
  by_cases hi : i.1 < N
  · rw [sum_fin_pad hNM _ fun r hr => by simp [hr]]
    have hsum : (∑ r : Fin N, (padGr hNM P).1 i ⟨r.1, lt_of_lt_of_le r.2 hNM⟩ *
        padEuclid hNM v ⟨r.1, lt_of_lt_of_le r.2 hNM⟩) = (P.1 *ᵥ v) ⟨i.1, hi⟩ :=
      Finset.sum_congr rfl fun r _ => by simp [hi, r.2]
    rw [hsum, hv]; simp [hi]
  · simp only [padEuclid_apply, dif_neg hi]
    exact Finset.sum_eq_zero fun r _ => by simp [hi]

/-- Pad a tangential structure `θ` from ambient dimension `N` to `M` (`N ≤ M`). -/
def padStructure {k N M : ℕ} (θ : TangentialStructure k N) (hNM : N ≤ M) : TangentialStructure k M where
  B := θ.B
  map := (padGr hNM).comp θ.map

/-- Norm-preserving map `Mθ θ → Mθ (padStructure θ hNM)` induced by `padEuclid`. -/
def padThomMap {k N M : ℕ} (θ : TangentialStructure k N) (hNM : N ≤ M) :
    C(Mθ θ, Mθ (padStructure θ hNM)) := by
  let lift : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) θ.tautBundle →
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (padStructure θ hNM).tautBundle :=
    fun p => Bundle.TotalSpace.mk p.1 ⟨padEuclid hNM p.2.1, padGr_mulVec_padEuclid hNM (θ.map p.1) p.2.1 p.2.2⟩
  have hcont : Continuous lift := by
    rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin k)) (TautFiber k M)
      (padStructure θ hNM).map).continuous_iff]
    refine (Pullback.continuous_proj _ _ θ.map).prodMk ?_
    rw [(isInducing_tautEmbed k M).continuous_iff]
    refine ((padStructure θ hNM).map.continuous.comp (Pullback.continuous_proj _ _ θ.map)).prodMk ?_
    have hv := continuous_snd.comp ((isInducing_tautEmbed k N).continuous.comp (Pullback.continuous_lift _ _ θ.map))
    refine (EuclideanSpace.equiv (Fin M) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    by_cases hi : i.1 < N
    · exact ((EuclideanSpace.proj ⟨i.1, hi⟩).continuous.comp hv).congr fun p => by simp [hi]; rfl
    · exact (continuous_const (y := (0 : ℝ))).congr fun p => by simp [hi]
  exact ⟨Thom.thomMap lift fun p => norm_padEuclid hNM p.2.1,
    continuous_thomMap lift hcont fun p => norm_padEuclid hNM p.2.1⟩

/-- A stabilized family of tangential structures defining a Thom spectrum `Mθ`. -/
structure TangentialSpectrumData where
  ambientDim : ℕ → ℕ
  theta : ∀ k, TangentialStructure k (ambientDim k)
  ambientDim_step : ∀ k, ambientDim k + 1 ≤ ambientDim (k + 1)
  stabHom : ∀ k, TangentialHom (padStructure (theta k).stabilize (ambientDim_step k)) (theta (k + 1))

/-- **General Thom spectrum `Mθ`** associated to any stabilized family of tangential structures. -/
def mthetaSpectrum (D : TangentialSpectrumData) : Spectrum where
  space k := Mθ (D.theta k)
  base k := mthetaBase (D.theta k)
  structMap k := (D.stabHom k).thomMap.comp ((padThomMap (D.theta k).stabilize (D.ambientDim_step k)).comp
    ⟨(D.theta k).mthetaStabilizeHomeomorph.symm, (D.theta k).mthetaStabilizeHomeomorph.symm.continuous⟩)
  structMap_base _ := rfl

/-- Explicit structure map `Σ MO(k, N) → MO(k + 1, N')` (`N + 1 ≤ N'`). -/
def moStructMap (k N N' : ℕ) (hN : N + 1 ≤ N') :
    C(ReducedSuspension (MO k N) (thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N)), MO (k + 1) N') :=
  let θ := unorientedStructure k N
  let e0 := mthetaUnorientedHomeomorph k N
  let eSusp : C(ReducedSuspension (MO k N) (thomBasepoint _ _), ReducedSuspension (Mθ θ) (mthetaBase θ)) :=
    suspMap ⟨e0.symm, e0.symm.continuous⟩ rfl
  let fStab : TangentialHom (padStructure θ.stabilize hN) (unorientedStructure (k + 1) N') :=
    ⟨(padGr hN).comp (stabilizeGrMap k N), fun _ => rfl⟩
  (⟨mthetaUnorientedHomeomorph (k + 1) N', (mthetaUnorientedHomeomorph (k + 1) N').continuous⟩ :
    C(Mθ (unorientedStructure (k + 1) N'), MO (k + 1) N')).comp (fStab.thomMap.comp
      ((padThomMap θ.stabilize hN).comp ((⟨θ.mthetaStabilizeHomeomorph.symm,
        θ.mthetaStabilizeHomeomorph.symm.continuous⟩ :
          C(ReducedSuspension (Mθ θ) (mthetaBase θ), Mθ θ.stabilize)).comp eSusp)))

@[simp] lemma moStructMap_base (k N N' : ℕ) (hN : N + 1 ≤ N') :
    moStructMap k N N' hN (suspBasepoint (thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N))) =
      thomBasepoint (EuclideanSpace ℝ (Fin (k + 1))) (TautFiber (k + 1) N') := rfl

/-- **The unoriented Thom spectrum `MO`** with `E_k = MO k (2 * k + 2)` and structure maps
`Σ MO(k, 2k + 2) → MO(k + 1, 2k + 4)`. -/
def moSpectrum : Spectrum where
  space k := MO k (2 * k + 2)
  base k := thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k (2 * k + 2))
  structMap k := moStructMap k (2 * k + 2) (2 * (k + 1) + 2) (by omega)
  structMap_base k := moStructMap_base k (2 * k + 2) (2 * (k + 1) + 2) (by omega)

/-- Sanity check: every structure map of `sphereSpectrum` is a bijection (`Σ S^n ≃ₜ S^{n+1}`). -/
theorem sphereSpectrum_structMap_bijective (n : ℕ) :
    Function.Bijective (sphereSpectrum.structMap n) := (suspSphereHomeomorph n).bijective

end CanonicalSpectra

end SymmetryPhysics.Topology.GeometricBordism.StableHomotopy
