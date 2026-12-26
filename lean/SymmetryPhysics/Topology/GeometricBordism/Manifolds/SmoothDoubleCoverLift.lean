/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothDoubleCover

/-!
# Path Lifting and Recognition Lemmas for Smooth Double Covers

Establishes uniqueness of connected lifts (`lift_unique_on_connected`), automatic smoothness of
continuous lifts (`contMDiff_of_continuous_lift`), recognition of smooth double-cover isomorphisms
from continuous deck-equivariant maps (`isoOfContinuousMap`), trivialization from a continuous
global section (`isoTrivialOfSection`), and 1D continuous path lifting on closed intervals
`[a, b]` (`exists_path_lift`).
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

namespace SmoothDoubleCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {B : Type u} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]

/-- Two continuous lifts into a smooth double cover over a connected space that agree at one point
are equal everywhere. -/
lemma lift_unique_on_connected {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (P : SmoothDoubleCover.{u} I B) {g₁ g₂ : X → P.Total}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hproj : ∀ x, P.proj (g₁ x) = P.proj (g₂ x)) {x₀ : X} (h0 : g₁ x₀ = g₂ x₀) :
    g₁ = g₂ := by
  let S : Set X := {x | g₁ x = g₂ x}
  let T : Set X := {x | g₁ x = P.deck (g₂ x)}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]; intro x hx
    have hxeq : g₁ x = g₂ x := hx
    obtain ⟨V, _, s, hVo, hgxV, _, _, _, _, _, hV, _⟩ := P.evenlyCoveredAt (g₁ x)
    refine ⟨g₁ ⁻¹' V ∩ g₂ ⁻¹' V, ?_, (hVo.preimage hg₁).inter (hVo.preimage hg₂),
      ⟨hgxV, by show g₂ x ∈ V; rw [← hxeq]; exact hgxV⟩⟩
    intro y ⟨hy1, hy2⟩; show g₁ y = g₂ y; rw [← hV _ hy1, ← hV _ hy2, hproj y]
  have hT_open : IsOpen T := by
    rw [isOpen_iff_forall_mem_open]; intro x hx
    have hxeq : g₁ x = P.deck (g₂ x) := hx
    obtain ⟨V, _, s, hVo, hgxV, _, _, _, _, _, hV, _⟩ := P.evenlyCoveredAt (g₁ x)
    refine ⟨g₁ ⁻¹' V ∩ (P.deck ∘ g₂) ⁻¹' V, ?_,
      (hVo.preimage hg₁).inter (hVo.preimage (P.continuous_deck.comp hg₂)),
      ⟨hgxV, by show P.deck (g₂ x) ∈ V; rw [← hxeq]; exact hgxV⟩⟩
    intro y ⟨hy1, hy2⟩; show g₁ y = P.deck (g₂ y)
    have h2 : s (P.proj (P.deck (g₂ y))) = P.deck (g₂ y) := hV _ hy2
    rw [← hV _ hy1, ← h2, P.proj_deck, hproj y]
  have hclopen : IsClopen S := by
    refine ⟨?_, hS_open⟩
    have hcomp : Sᶜ = T := by
      ext x; simp only [mem_compl_iff, mem_ofPred_eq, S, T]
      constructor
      · intro hne
        rcases P.fiber_two (g₂ x) (g₁ x) (hproj x).symm with h | h
        · exact (hne h).elim
        · exact h
      · intro hdeck heq; exact P.deck_ne (g₂ x) (heq.symm.trans hdeck).symm
    rw [← isOpen_compl_iff, hcomp]; exact hT_open
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · exact (Set.notMem_empty x₀ (hemp ▸ h0)).elim
  · ext x; have : x ∈ S := huniv.symm ▸ mem_univ x; exact this

/-- Any continuous lift `g : M → P.Total` of a smooth map `f : M → B` is automatically smooth. -/
lemma contMDiff_of_continuous_lift {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    (P : SmoothDoubleCover.{u} I B) {f : M → B} {g : M → P.Total}
    (hf : ContMDiff IM I ∞ f) (hg : Continuous g) (hfg : ∀ x, P.proj (g x) = f x) :
    ContMDiff IM I ∞ g := by
  intro x₀
  obtain ⟨V, U, s, hVo, hgx₀V, hUo, hfx₀U, _, _, _, hV, hs⟩ := P.evenlyCoveredAt (g x₀)
  have hfx₀U' : f x₀ ∈ U := hfg x₀ ▸ hfx₀U
  have hW : g ⁻¹' V ∩ f ⁻¹' U ∈ 𝓝 x₀ :=
    ((hVo.preimage hg).inter (hUo.preimage hf.continuous)).mem_nhds ⟨hgx₀V, hfx₀U'⟩
  have hcomp : ContMDiffAt IM I ∞ (s ∘ f) x₀ :=
    (hs.contMDiffAt (hUo.mem_nhds hfx₀U')).comp x₀ (hf x₀)
  exact hcomp.congr_of_eventuallyEq (Filter.mem_of_superset hW fun x hx ↦ by
    change g x = s (f x); rw [← hfg x, hV _ hx.1])

/-- Any continuous deck-equivariant map `φ : P₁.Total → P₂.Total` over `B` is automatically a
smooth double-cover isomorphism `SmoothDoubleCoverIso P₁ P₂`. -/
def isoOfContinuousMap {P₁ P₂ : SmoothDoubleCover.{u} I B} (φ : P₁.Total → P₂.Total)
    (hcont : Continuous φ) (hproj : ∀ p, P₂.proj (φ p) = P₁.proj p)
    (hdeck : ∀ p, φ (P₁.deck p) = P₂.deck (φ p)) : SmoothDoubleCoverIso P₁ P₂ := by
  have hbij : Function.Bijective φ := by
    refine ⟨fun p q h ↦ ?_, fun q ↦ ?_⟩
    · rcases P₁.fiber_two p q ((hproj p).symm.trans ((congrArg P₂.proj h).trans (hproj q))) with rfl | rfl
      · rfl
      · exact (P₂.deck_ne (φ p) (h.trans (hdeck p)).symm).elim
    · obtain ⟨p, hp⟩ := P₁.proj_surjective (P₂.proj q)
      rcases P₂.fiber_two (φ p) q ((hproj p).trans hp) with rfl | rfl
      · exact ⟨p, rfl⟩
      · exact ⟨P₁.deck p, hdeck p⟩
  let e := Equiv.ofBijective φ hbij
  have hmd_to : ContMDiff I I ∞ φ := P₂.contMDiff_of_continuous_lift P₁.contMDiff_proj hcont hproj
  have hmd_inv : ContMDiff I I ∞ e.symm := by
    intro q; let p := e.symm q; have hφp : φ p = q := e.apply_symm_apply q
    obtain ⟨V₁, U₁, s₁, _, hpV₁, hU₁o, hpU₁, _, _, hU₁, hV₁, hs₁⟩ := P₁.evenlyCoveredAt p
    obtain ⟨V₂, _, s₂, hV₂o, hqV₂, _, _, _, _, _, hV₂, _⟩ := P₂.evenlyCoveredAt q
    let U' : Set B := U₁ ∩ s₁ ⁻¹' (φ ⁻¹' V₂)
    have hU'o : IsOpen U' := (hcont.comp_continuousOn hs₁.continuousOn).isOpen_inter_preimage hU₁o hV₂o
    have hqU' : P₂.proj q ∈ U' := ⟨hφp ▸ (hproj p).symm ▸ hpU₁, by
      show φ (s₁ (P₂.proj q)) ∈ V₂; rw [← hφp, hproj p, hV₁ p hpV₁, hφp]; exact hqV₂⟩
    have hW : V₂ ∩ P₂.proj ⁻¹' U' ∈ 𝓝 q := (hV₂o.inter (hU'o.preimage P₂.continuous_proj)).mem_nhds ⟨hqV₂, hqU'⟩
    have hloc : ContMDiffAt I I ∞ (s₁ ∘ P₂.proj) q :=
      (hs₁.contMDiffAt (hU₁o.mem_nhds hqU'.1)).comp q (P₂.contMDiff_proj q)
    exact hloc.congr_of_eventuallyEq (Filter.mem_of_superset hW fun y hy ↦ by
      change e.symm y = s₁ (P₂.proj y); rw [Equiv.symm_apply_eq]; change y = φ (s₁ (P₂.proj y))
      have h1 : φ (s₁ (P₂.proj y)) ∈ V₂ := hy.2.2
      have h2 : P₂.proj (φ (s₁ (P₂.proj y))) = P₂.proj y := (hproj _).trans (hU₁ _ hy.2.1).2
      calc y = s₂ (P₂.proj y) := (hV₂ _ hy.1).symm
        _ = s₂ (P₂.proj (φ (s₁ (P₂.proj y)))) := congrArg s₂ h2.symm
        _ = φ (s₁ (P₂.proj y)) := hV₂ _ h1)
  exact { toDiffeomorph := { toEquiv := e, contMDiff_toFun := hmd_to, contMDiff_invFun := hmd_inv }, proj_comp := hproj }

/-- A smooth double cover admitting a continuous global section is isomorphic to the trivial cover. -/
def isoTrivialOfSection [T2Space B] [CompactSpace B] (P : SmoothDoubleCover.{u} I B)
    (σ : B → P.Total) (hσ : Continuous σ) (hproj : ∀ b, P.proj (σ b) = b) :
    SmoothDoubleCoverIso (SmoothDoubleCover.trivial (I := I) (B := B)) P :=
  isoOfContinuousMap (Sum.elim σ (P.deck ∘ σ))
    (Continuous.sumElim hσ (P.continuous_deck.comp hσ))
    (fun x ↦ by rcases x with b | b <;> simp [SmoothDoubleCover.trivial, P.proj_deck, hproj])
    (fun x ↦ by rcases x with b | b <;> simp [SmoothDoubleCover.trivial, P.deck_deck])

/-- Glue two continuous functions on `[a, c]` and `[c, d]` that agree at `c` into a continuous
function on `[a, d]`. -/
lemma continuous_glue_Icc {X : Type*} [TopologicalSpace X] {a c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) {f : Icc a c → X} {g : Icc c d → X}
    (hf : Continuous f) (hg : Continuous g)
    (heq : f ⟨c, hac, le_rfl⟩ = g ⟨c, le_rfl, hcd⟩) :
    Continuous (fun t : Icc a d ↦
      if h : t.1 ≤ c then f ⟨t.1, t.2.1, h⟩ else g ⟨t.1, le_of_not_ge h, t.2.2⟩) := by
  let F : Icc a d → X := fun t ↦
    if h : t.1 ≤ c then f ⟨t.1, t.2.1, h⟩ else g ⟨t.1, le_of_not_ge h, t.2.2⟩
  let f' : Icc a d → X := fun t ↦
    f ⟨min t.1 c, le_min t.2.1 hac, min_le_right _ _⟩
  let g' : Icc a d → X := fun t ↦
    g ⟨max t.1 c, le_max_right _ _, max_le t.2.2 hcd⟩
  have hf' : Continuous f' := hf.comp (Continuous.subtype_mk (continuous_subtype_val.min continuous_const) _)
  have hg' : Continuous g' := hg.comp (Continuous.subtype_mk (continuous_subtype_val.max continuous_const) _)
  rw [continuous_iff_isClosed]; intro K hK
  have hpre : F ⁻¹' K = ({t : Icc a d | t.1 ≤ c} ∩ f' ⁻¹' K) ∪ ({t : Icc a d | c ≤ t.1} ∩ g' ⁻¹' K) := by
    ext t; simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq]
    by_cases h : t.1 ≤ c
    · have hF : F t = f' t := by
        simp only [F, f', dif_pos h]; congr 1; apply Subtype.ext; exact (min_eq_left h).symm
      constructor
      · intro ht; exact Or.inl ⟨h, hF ▸ ht⟩
      · rintro (⟨_, h1⟩ | ⟨hge, h2⟩)
        · exact hF.symm ▸ h1
        · have htc : t.1 = c := le_antisymm h hge
          have hFg : F t = g' t := by
            simp only [F, g', dif_pos h]
            have h1' : (⟨t.1, t.2.1, h⟩ : Icc a c) = ⟨c, hac, le_rfl⟩ := Subtype.ext htc
            have h2' : (⟨max t.1 c, le_max_right _ _, max_le t.2.2 hcd⟩ : Icc c d) = ⟨c, le_rfl, hcd⟩ :=
              Subtype.ext (by simp [htc])
            rw [h1', h2']; exact heq
          exact hFg.symm ▸ h2
    · have hge : c ≤ t.1 := le_of_not_ge h
      have hF : F t = g' t := by
        simp only [F, g', dif_neg h]; congr 1; apply Subtype.ext; exact (max_eq_left hge).symm
      constructor
      · intro ht; exact Or.inr ⟨hge, hF ▸ ht⟩
      · rintro (⟨hle, _⟩ | ⟨_, h2⟩)
        · exact (h hle).elim
        · exact hF.symm ▸ h2
  rw [hpre]
  exact ((isClosed_le continuous_subtype_val continuous_const).inter (hK.preimage hf')).union
    ((isClosed_le continuous_const continuous_subtype_val).inter (hK.preimage hg'))

/-- Unique continuous path lifting along a curve `γ : ℝ → B` on `[a, b]` into a smooth double cover. -/
lemma exists_path_lift (P : SmoothDoubleCover.{u} I B) {γ : ℝ → B} (hγ : Continuous γ)
    {a b : ℝ} (hab : a ≤ b) {p₀ : P.Total} (hp₀ : P.proj p₀ = γ a) :
    ∃ Γ : Icc a b → P.Total, Continuous Γ ∧ Γ ⟨a, left_mem_Icc.mpr hab⟩ = p₀ ∧
      ∀ t : Icc a b, P.proj (Γ t) = γ t.1 := by
  let S : Set ℝ := {t | ∃ (hat : a ≤ t), t ≤ b ∧ ∃ Γ : Icc a t → P.Total,
    Continuous Γ ∧ Γ ⟨a, le_rfl, hat⟩ = p₀ ∧ ∀ s : Icc a t, P.proj (Γ s) = γ s.1}
  have haS : a ∈ S := ⟨le_rfl, hab, fun _ ↦ p₀, continuous_const, rfl, fun s ↦ by
    have : s.1 = a := le_antisymm s.2.2 s.2.1; rw [this, hp₀]⟩
  have hbdd : BddAbove S := ⟨b, fun _ ht ↦ ht.choose_spec.1⟩
  let c := sSup S
  have hac : a ≤ c := le_csSup hbdd haS
  have hcb : c ≤ b := csSup_le ⟨a, haS⟩ fun _ ht ↦ ht.choose_spec.1
  obtain ⟨qc, hqc⟩ := P.proj_surjective (γ c)
  obtain ⟨_, U, s, _, _, hUo, hqcU, _, _, hU, _, hs⟩ := P.evenlyCoveredAt qc
  rw [hqc] at hqcU
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp ((hUo.preimage hγ).mem_nhds hqcU)
  have ht1 : ∃ t₁ ∈ S, c - δ < t₁ ∧ t₁ ≤ c := by
    by_cases hca : c = a
    · exact ⟨a, haS, by linarith, hca.symm.le⟩
    · obtain ⟨t₁, ht₁S, ht₁gt⟩ := (lt_csSup_iff hbdd ⟨a, haS⟩).mp (show c - δ < c by linarith)
      exact ⟨t₁, ht₁S, ht₁gt, le_csSup hbdd ht₁S⟩
  obtain ⟨t₁, ⟨hat₁, _, Γ₁, hΓ₁_cont, hΓ₁_0, hΓ₁_proj⟩, ht₁_gt, ht₁_le⟩ := ht1
  let d := min b (c + δ / 2)
  have ht₁d : t₁ ≤ d := le_min (ht₁_le.trans hcb) (by linarith)
  have hmapU : ∀ t ∈ Icc t₁ d, γ t ∈ U := fun t ht ↦ hδ <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2, min_le_right b (c + δ / 2)]⟩
  have hγ_t₁ : γ t₁ ∈ U := hmapU t₁ ⟨le_rfl, ht₁d⟩
  have hloc : ∃ g : Icc t₁ d → P.Total, Continuous g ∧
      g ⟨t₁, le_rfl, ht₁d⟩ = Γ₁ ⟨t₁, hat₁, le_rfl⟩ ∧ ∀ t : Icc t₁ d, P.proj (g t) = γ t.1 := by
    have hcomp : Continuous (fun t : Icc t₁ d ↦ s (γ t.1)) :=
      (continuousOn_iff_continuous_domRestrict.mp hs.continuousOn).comp
        (Continuous.subtype_mk (hγ.comp continuous_subtype_val) fun t ↦ hmapU t.1 t.2)
    rcases P.fiber_two (s (γ t₁)) (Γ₁ ⟨t₁, hat₁, le_rfl⟩)
      ((hU _ hγ_t₁).2.trans (hΓ₁_proj ⟨t₁, hat₁, le_rfl⟩).symm) with heq | heq
    · exact ⟨fun t ↦ s (γ t.1), hcomp, heq.symm, fun t ↦ (hU _ (hmapU t.1 t.2)).2⟩
    · exact ⟨fun t ↦ P.deck (s (γ t.1)), P.continuous_deck.comp hcomp, heq.symm,
        fun t ↦ (P.proj_deck _).trans (hU _ (hmapU t.1 t.2)).2⟩
  obtain ⟨g, hg_cont, hg_eq, hg_proj⟩ := hloc
  have hdS : d ∈ S := by
    refine ⟨hat₁.trans ht₁d, min_le_left _ _,
      fun t ↦ if h : t.1 ≤ t₁ then Γ₁ ⟨t.1, t.2.1, h⟩ else g ⟨t.1, le_of_not_ge h, t.2.2⟩,
      continuous_glue_Icc hat₁ ht₁d hΓ₁_cont hg_cont hg_eq.symm, ?_, ?_⟩
    · simp only [dif_pos hat₁]; exact hΓ₁_0
    · intro t; by_cases h : t.1 ≤ t₁
      · simp only [dif_pos h]; exact hΓ₁_proj _
      · simp only [dif_neg h]; exact hg_proj _
  have hdc : d ≤ c := le_csSup hbdd hdS
  have hbc : b ≤ c := by
    by_contra hlt; push Not at hlt
    have : c < d := lt_min hlt (by linarith)
    linarith
  have hdb : d = b := le_antisymm (min_le_left _ _) (le_min le_rfl (by linarith))
  rw [hdb] at hdS
  exact hdS.choose_spec.2

/-! ### Tensor Product (Baer Sum) of Two Smooth Double Covers -/

section Tensor

variable [T2Space B]

/-- Fiber product `P₁ ×_B P₂` of two smooth double covers over `B`. -/
abbrev tensorPair (P₁ P₂ : SmoothDoubleCover.{u} I B) : Type u :=
  { p : P₁.Total × P₂.Total // P₁.proj p.1 = P₂.proj p.2 }

instance (P₁ P₂ : SmoothDoubleCover.{u} I B) : CompactSpace (tensorPair P₁ P₂) :=
  isCompact_iff_compactSpace.mp
    (isClosed_eq (P₁.continuous_proj.comp continuous_fst) (P₂.continuous_proj.comp continuous_snd)).isCompact

/-- Diagonal `ZMod 2` equivalence relation `(p₁, p₂) ~ (deck₁ p₁, deck₂ p₂)` on `P₁ ×_B P₂`. -/
def tensorSetoid (P₁ P₂ : SmoothDoubleCover.{u} I B) : Setoid (tensorPair P₁ P₂) where
  r p q := q = p ∨ (q.1.1 = P₁.deck p.1.1 ∧ q.1.2 = P₂.deck p.1.2)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro p q (rfl | ⟨h1, h2⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨by rw [h1, P₁.deck_deck], by rw [h2, P₂.deck_deck]⟩
      trans := by
        rintro p q r (rfl | ⟨h1, h2⟩) (rfl | ⟨h3, h4⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨h3, h4⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl (Subtype.ext (Prod.ext (by rw [h3, h1, P₁.deck_deck]) (by rw [h4, h2, P₂.deck_deck]))) }

/-- Total space of the tensor product `P₁ ⊗ P₂` over `B`. -/
abbrev tensorTotal (P₁ P₂ : SmoothDoubleCover.{u} I B) : Type u :=
  Quotient (tensorSetoid P₁ P₂)

/-- Projection `P₁ ⊗ P₂ → B`. -/
def tensorProj (P₁ P₂ : SmoothDoubleCover.{u} I B) : tensorTotal P₁ P₂ → B :=
  Quotient.lift (fun p ↦ P₁.proj p.1.1) fun p q h ↦ by
    rcases h with rfl | ⟨h1, _⟩
    · rfl
    · rw [h1, P₁.proj_deck]

omit [IsManifold I ∞ B] [T2Space B] in
lemma continuous_tensorProj (P₁ P₂ : SmoothDoubleCover.{u} I B) : Continuous (tensorProj P₁ P₂) :=
  (P₁.continuous_proj.comp (continuous_fst.comp continuous_subtype_val)).quotient_lift _

/-- Deck involution `[(p₁, p₂)] ↦ [(deck₁ p₁, p₂)]` on `P₁ ⊗ P₂`. -/
def tensorDeck (P₁ P₂ : SmoothDoubleCover.{u} I B) : tensorTotal P₁ P₂ → tensorTotal P₁ P₂ :=
  Quotient.lift (fun p ↦ Quotient.mk (tensorSetoid P₁ P₂)
    ⟨(P₁.deck p.1.1, p.1.2), (P₁.proj_deck _).trans p.2⟩) fun p q h ↦ Quotient.sound <| by
      rcases h with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨by simp [h1, P₁.deck_deck], h2⟩

omit [IsManifold I ∞ B] [T2Space B] in
lemma continuous_tensorDeck (P₁ P₂ : SmoothDoubleCover.{u} I B) : Continuous (tensorDeck P₁ P₂) :=
  (continuous_quotient_mk'.comp (Continuous.subtype_mk
    ((P₁.continuous_deck.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _)).quotient_lift _

private def mkTensorChart (P₁ P₂ : SmoothDoubleCover.{u} I B)
    (e : OpenPartialHomeomorph B H) (V₁ : Set P₁.Total) (U₁ : Set B) (s₁ : B → P₁.Total)
    (V₂ : Set P₂.Total) (U₂ : Set B) (s₂ : B → P₂.Total)
    (hV₁o : IsOpen V₁) (hU₁o : IsOpen U₁) (hV₂o : IsOpen V₂) (hU₂o : IsOpen U₂)
    (hU₁ : ∀ b ∈ U₁, s₁ b ∈ V₁ ∧ P₁.proj (s₁ b) = b) (hV₁ : ∀ q ∈ V₁, s₁ (P₁.proj q) = q) (hs₁ : ContinuousOn s₁ U₁)
    (hU₂ : ∀ b ∈ U₂, s₂ b ∈ V₂ ∧ P₂.proj (s₂ b) = b) (hV₂ : ∀ q ∈ V₂, s₂ (P₂.proj q) = q) (hs₂ : ContinuousOn s₂ U₂) :
    OpenPartialHomeomorph (tensorTotal P₁ P₂) H :=
  open Classical in
  let S : Set B := e.source ∩ (U₁ ∩ U₂)
  let T : Set H := e.target ∩ e.symm ⁻¹' (U₁ ∩ U₂)
  have hSo : IsOpen S := e.open_source.inter (hU₁o.inter hU₂o)
  have hTo : IsOpen T := e.continuousOn_invFun.isOpen_inter_preimage e.open_target (hU₁o.inter hU₂o)
  let W : Set (tensorTotal P₁ P₂) :=
    Quotient.mk (tensorSetoid P₁ P₂) '' {p : tensorPair P₁ P₂ | P₁.proj p.1.1 ∈ S ∧ p.1.1 ∈ V₁ ∧ p.1.2 ∈ V₂}
  have hWo : IsOpen W := by
    rw [isOpen_coinduced]
    change IsOpen (Quotient.mk (tensorSetoid P₁ P₂) ⁻¹' W)
    have hpre : Quotient.mk (tensorSetoid P₁ P₂) ⁻¹' W =
        {p : tensorPair P₁ P₂ | P₁.proj p.1.1 ∈ S ∧
          ((p.1.1 ∈ V₁ ∧ p.1.2 ∈ V₂) ∨ (P₁.deck p.1.1 ∈ V₁ ∧ P₂.deck p.1.2 ∈ V₂))} := by
      ext p; constructor
      · rintro ⟨q, ⟨hqS, hq1, hq2⟩, hqp⟩
        rcases Quotient.exact hqp with rfl | ⟨h1, h2⟩
        · exact ⟨hqS, Or.inl ⟨hq1, hq2⟩⟩
        · exact ⟨by rw [h1, P₁.proj_deck]; exact hqS, Or.inr ⟨by rw [h1, P₁.deck_deck]; exact hq1,
            by rw [h2, P₂.deck_deck]; exact hq2⟩⟩
      · rintro ⟨hpS, ⟨hp1, hp2⟩ | ⟨hd1, hd2⟩⟩
        · exact ⟨p, ⟨hpS, hp1, hp2⟩, rfl⟩
        · refine ⟨⟨(P₁.deck p.1.1, P₂.deck p.1.2), by rw [P₁.proj_deck, P₂.proj_deck, p.2]⟩,
            ⟨by rw [P₁.proj_deck]; exact hpS, hd1, hd2⟩,
            Quotient.sound (Or.inr ⟨by simp [P₁.deck_deck], by simp [P₂.deck_deck]⟩)⟩
    rw [hpre]
    exact (hSo.preimage (P₁.continuous_proj.comp (continuous_fst.comp continuous_subtype_val))).inter <|
      ((hV₁o.preimage (continuous_fst.comp continuous_subtype_val)).inter
        (hV₂o.preimage (continuous_snd.comp continuous_subtype_val))).union
      ((hV₁o.preimage (P₁.continuous_deck.comp (continuous_fst.comp continuous_subtype_val))).inter
        (hV₂o.preimage (P₂.continuous_deck.comp (continuous_snd.comp continuous_subtype_val))))
  { toFun := fun x ↦ e (tensorProj P₁ P₂ x)
    invFun := fun y ↦
      if hy : y ∈ T then
        Quotient.mk (tensorSetoid P₁ P₂) ⟨(s₁ (e.symm y), s₂ (e.symm y)), (hU₁ _ hy.2.1).2.trans (hU₂ _ hy.2.2).2.symm⟩
      else
        Quotient.mk (tensorSetoid P₁ P₂) ⟨((P₁.proj_surjective (e.symm y)).choose, (P₂.proj_surjective (e.symm y)).choose),
          (P₁.proj_surjective (e.symm y)).choose_spec.trans (P₂.proj_surjective (e.symm y)).choose_spec.symm⟩
    source := W, target := T
    map_source' := fun _ ⟨p, ⟨hpS, _, _⟩, hpx⟩ ↦ by
      rw [← hpx]; refine ⟨e.map_source hpS.1, ?_⟩
      show e.symm (e (P₁.proj p.1.1)) ∈ U₁ ∩ U₂; rw [e.left_inv hpS.1]; exact hpS.2
    map_target' := fun y hy ↦ by
      simp only [dif_pos hy]
      exact ⟨_, ⟨by rw [(hU₁ _ hy.2.1).2]; exact ⟨e.map_target hy.1, hy.2⟩, (hU₁ _ hy.2.1).1, (hU₂ _ hy.2.2).1⟩, rfl⟩
    left_inv' := fun _ ⟨p, ⟨hpS, hp1, hp2⟩, hpx⟩ ↦ by
      rw [← hpx]
      have hT : e (tensorProj P₁ P₂ (Quotient.mk (tensorSetoid P₁ P₂) p)) ∈ T := ⟨e.map_source hpS.1, by
        show e.symm (e (P₁.proj p.1.1)) ∈ U₁ ∩ U₂; rw [e.left_inv hpS.1]; exact hpS.2⟩
      simp only [dif_pos hT]
      refine Quotient.sound (Or.inl (Subtype.ext (Prod.ext ?_ ?_)))
      · change p.1.1 = s₁ (e.symm (e (P₁.proj p.1.1))); rw [e.left_inv hpS.1, hV₁ _ hp1]
      · change p.1.2 = s₂ (e.symm (e (P₁.proj p.1.1))); rw [e.left_inv hpS.1, p.2, hV₂ _ hp2]
    right_inv' := fun y hy ↦ by
      simp only [dif_pos hy]
      show e (P₁.proj (s₁ (e.symm y))) = y; rw [(hU₁ _ hy.2.1).2, e.right_inv hy.1]
    open_source := hWo, open_target := hTo
    continuousOn_toFun := e.continuousOn_toFun.comp (continuous_tensorProj P₁ P₂).continuousOn
      fun _ ⟨_, ⟨hpS, _, _⟩, hpx⟩ ↦ hpx ▸ hpS.1
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heinv : Continuous (fun y : T ↦ e.symm y.1) :=
        (continuousOn_iff_continuous_domRestrict.mp e.continuousOn_invFun).comp
          (Continuous.subtype_mk continuous_subtype_val fun y ↦ y.2.1)
      have hpair : Continuous (fun y : T ↦ (⟨(s₁ (e.symm y.1), s₂ (e.symm y.1)),
          (hU₁ _ y.2.2.1).2.trans (hU₂ _ y.2.2.2).2.symm⟩ : tensorPair P₁ P₂)) :=
        Continuous.subtype_mk
          (((continuousOn_iff_continuous_domRestrict.mp hs₁).comp (Continuous.subtype_mk heinv fun y ↦ y.2.2.1)).prodMk
            ((continuousOn_iff_continuous_domRestrict.mp hs₂).comp (Continuous.subtype_mk heinv fun y ↦ y.2.2.2))) _
      exact (continuous_quotient_mk'.comp hpair).congr fun ⟨y, hy⟩ ↦ by simp only [Set.domRestrict, dif_pos hy]; rfl }

/-- Tensor product (Baer sum) `P₁ ⊗ P₂` of two smooth 2-sheeted covers over the same base `B`. -/
def tensor (P₁ P₂ : SmoothDoubleCover.{u} I B) : SmoothDoubleCover.{u} I B := by
  have hfiber : ∀ x₁ x₂ : tensorTotal P₁ P₂, tensorProj P₁ P₂ x₁ = tensorProj P₁ P₂ x₂ →
      x₂ = x₁ ∨ x₂ = tensorDeck P₁ P₂ x₁ := fun x₁ x₂ h ↦ by
    induction x₁ using Quotient.inductionOn' with | h p₁ =>
    induction x₂ using Quotient.inductionOn' with | h p₂ =>
    rcases P₁.fiber_two p₁.1.1 p₂.1.1 h with h1 | h1 <;>
    rcases P₂.fiber_two p₁.1.2 p₂.1.2 (p₁.2.symm.trans (h.trans p₂.2)) with h2 | h2
    · exact Or.inl (Quotient.sound (Or.inl (Subtype.ext (Prod.ext h1.symm h2.symm))))
    · exact Or.inr (Quotient.sound (Or.inr ⟨by simp [h1], by simp [h2, P₂.deck_deck]⟩))
    · exact Or.inr (Quotient.sound (Or.inl (Subtype.ext (Prod.ext h1.symm h2.symm))))
    · exact Or.inl (Quotient.sound (Or.inr ⟨by rw [h1, P₁.deck_deck], by rw [h2, P₂.deck_deck]⟩))
  have hdeck_ne : ∀ x : tensorTotal P₁ P₂, tensorDeck P₁ P₂ x ≠ x := fun x ↦ by
    induction x using Quotient.inductionOn' with | h p =>
    intro h; rcases Quotient.exact h with heq | ⟨_, h2⟩
    · exact P₁.deck_ne p.1.1 (congrArg (fun q : tensorPair P₁ P₂ ↦ q.1.1) heq).symm
    · exact P₂.deck_ne p.1.2 h2.symm
  letI : T2Space (tensorTotal P₁ P₂) := ⟨fun x₁ x₂ hne ↦ by
    by_cases hproj : tensorProj P₁ P₂ x₁ = tensorProj P₁ P₂ x₂
    · rw [(hfiber x₁ x₂ hproj).resolve_left (Ne.symm hne)]
      induction x₁ using Quotient.inductionOn' with | h p₁ =>
      obtain ⟨V₁, U₁, s₁, hV₁o, hp₁V₁, hU₁o, hp₁U₁, hdisj₁, _, hU₁, hV₁, hs₁⟩ := P₁.evenlyCoveredAt p₁.1.1
      obtain ⟨V₂, U₂, s₂, hV₂o, hp₂V₂, hU₂o, hp₂U₂, hdisj₂, _, hU₂, hV₂, hs₂⟩ := P₂.evenlyCoveredAt p₁.1.2
      let e := chartAt H (P₁.proj p₁.1.1)
      let ch₁ := mkTensorChart P₁ P₂ e V₁ U₁ s₁ V₂ U₂ s₂ hV₁o hU₁o hV₂o hU₂o hU₁ hV₁ hs₁.continuousOn hU₂ hV₂ hs₂.continuousOn
      have hV₁'o : IsOpen (P₁.deck '' V₁) := by
        have : P₁.deck '' V₁ = P₁.deck ⁻¹' V₁ := by
          ext q; exact ⟨fun ⟨a, ha, h⟩ ↦ by rw [← h]; show P₁.deck (P₁.deck a) ∈ V₁; rw [P₁.deck_deck]; exact ha,
            fun hq ↦ ⟨P₁.deck q, hq, P₁.deck_deck q⟩⟩
        rw [this]; exact hV₁o.preimage P₁.continuous_deck
      let ch₂ := mkTensorChart P₁ P₂ e (P₁.deck '' V₁) U₁ (P₁.deck ∘ s₁) V₂ U₂ s₂ hV₁'o hU₁o hV₂o hU₂o
        (fun b hb ↦ ⟨⟨s₁ b, (hU₁ b hb).1, rfl⟩, (P₁.proj_deck _).trans (hU₁ b hb).2⟩)
        (fun q ⟨a, ha, hqa⟩ ↦ by rw [← hqa, comp_apply, P₁.proj_deck, hV₁ a ha])
        (P₁.continuous_deck.comp_continuousOn hs₁.continuousOn) hU₂ hV₂ hs₂.continuousOn
      have hp₂U₂' : P₁.proj p₁.1.1 ∈ U₂ := p₁.2.symm ▸ hp₂U₂
      refine ⟨ch₁.source, ch₂.source, ch₁.open_source, ch₂.open_source,
        ⟨p₁, ⟨⟨mem_chart_source H _, hp₁U₁, hp₂U₂'⟩, hp₁V₁, hp₂V₂⟩, rfl⟩,
        ⟨⟨(P₁.deck p₁.1.1, p₁.1.2), (P₁.proj_deck _).trans p₁.2⟩,
          ⟨⟨by rw [P₁.proj_deck]; exact mem_chart_source H _, by rw [P₁.proj_deck]; exact hp₁U₁,
            by rw [P₁.proj_deck]; exact hp₂U₂'⟩, ⟨p₁.1.1, hp₁V₁, rfl⟩, hp₂V₂⟩, rfl⟩, ?_⟩
      rw [Set.disjoint_left]; rintro _ ⟨q₁, ⟨_, hq₁1, hq₁2⟩, rfl⟩ ⟨q₂, ⟨_, ⟨a, haV₁, hqa⟩, hq₂2⟩, hqeq⟩
      rcases Quotient.exact hqeq with rfl | ⟨h1, h2⟩
      · exact Set.disjoint_left.mp hdisj₁ hq₁1 ⟨a, haV₁, hqa⟩
      · exact Set.disjoint_left.mp hdisj₂ hq₁2 ⟨q₂.1.2, hq₂2, h2.symm⟩
    · obtain ⟨O₁, O₂, hO₁o, hO₂o, h1, h2, hd⟩ := t2_separation hproj
      exact ⟨tensorProj P₁ P₂ ⁻¹' O₁, tensorProj P₁ P₂ ⁻¹' O₂, hO₁o.preimage (continuous_tensorProj P₁ P₂),
        hO₂o.preimage (continuous_tensorProj P₁ P₂), h1, h2, hd.preimage _⟩⟩
  letI : ChartedSpace H (tensorTotal P₁ P₂) :=
    { atlas := {φ | ∃ (e : OpenPartialHomeomorph B H) (_ : e ∈ atlas H B)
        (V₁ : Set P₁.Total) (U₁ : Set B) (s₁ : B → P₁.Total)
        (V₂ : Set P₂.Total) (U₂ : Set B) (s₂ : B → P₂.Total)
        (hV₁o : IsOpen V₁) (hU₁o : IsOpen U₁) (hV₂o : IsOpen V₂) (hU₂o : IsOpen U₂)
        (hU₁ : ∀ b ∈ U₁, s₁ b ∈ V₁ ∧ P₁.proj (s₁ b) = b) (hV₁ : ∀ q ∈ V₁, s₁ (P₁.proj q) = q) (hs₁ : ContinuousOn s₁ U₁)
        (hU₂ : ∀ b ∈ U₂, s₂ b ∈ V₂ ∧ P₂.proj (s₂ b) = b) (hV₂ : ∀ q ∈ V₂, s₂ (P₂.proj q) = q) (hs₂ : ContinuousOn s₂ U₂),
        φ = mkTensorChart P₁ P₂ e V₁ U₁ s₁ V₂ U₂ s₂ hV₁o hU₁o hV₂o hU₂o hU₁ hV₁ hs₁ hU₂ hV₂ hs₂}
      chartAt := fun x ↦
        let p := Quotient.out x; let h₁ := P₁.evenlyCoveredAt p.1.1; let h₂ := P₂.evenlyCoveredAt p.1.2
        mkTensorChart P₁ P₂ (chartAt H (P₁.proj p.1.1))
          h₁.choose h₁.choose_spec.choose h₁.choose_spec.choose_spec.choose
          h₂.choose h₂.choose_spec.choose h₂.choose_spec.choose_spec.choose
          h₁.choose_spec.choose_spec.choose_spec.1 h₁.choose_spec.choose_spec.choose_spec.2.2.1
          h₂.choose_spec.choose_spec.choose_spec.1 h₂.choose_spec.choose_spec.choose_spec.2.2.1
          h₁.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1 h₁.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1
          h₁.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.continuousOn
          h₂.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1 h₂.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1
          h₂.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.continuousOn
      mem_chart_source := fun x ↦ by
        let p := Quotient.out x; let h₁ := P₁.evenlyCoveredAt p.1.1; let h₂ := P₂.evenlyCoveredAt p.1.2
        exact ⟨p, ⟨⟨mem_chart_source H _, h₁.choose_spec.choose_spec.choose_spec.2.2.2.1,
          p.2.symm ▸ h₂.choose_spec.choose_spec.choose_spec.2.2.2.1⟩,
          h₁.choose_spec.choose_spec.choose_spec.2.1, h₂.choose_spec.choose_spec.choose_spec.2.1⟩, Quotient.out_eq x⟩
      chart_mem_atlas := fun x ↦
        let p := Quotient.out x; let h₁ := P₁.evenlyCoveredAt p.1.1; let h₂ := P₂.evenlyCoveredAt p.1.2
        ⟨chartAt H (P₁.proj p.1.1), chart_mem_atlas H _,
          h₁.choose, h₁.choose_spec.choose, h₁.choose_spec.choose_spec.choose,
          h₂.choose, h₂.choose_spec.choose, h₂.choose_spec.choose_spec.choose,
          h₁.choose_spec.choose_spec.choose_spec.1, h₁.choose_spec.choose_spec.choose_spec.2.2.1,
          h₂.choose_spec.choose_spec.choose_spec.1, h₂.choose_spec.choose_spec.choose_spec.2.2.1,
          h₁.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1, h₁.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1,
          h₁.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.continuousOn,
          h₂.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1, h₂.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1,
          h₂.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.continuousOn, rfl⟩ }
  haveI : IsManifold I ∞ (tensorTotal P₁ P₂) := by
    classical
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨e₁, he₁, V₁, U₁, s₁, V₂, U₂, s₂, hV₁o, hU₁o, hV₂o, hU₂o, hU₁, hV₁, hs₁, hU₂, hV₂, hs₂, rfl⟩
               ⟨e₂, he₂, V₁', U₁', s₁', V₂', U₂', s₂', hV₁'o, hU₁'o, hV₂'o, hU₂'o, hU₁', hV₁', hs₁', hU₂', hV₂', hs₂', rfl⟩
    have hc := (StructureGroupoid.compatible (contDiffGroupoid ∞ I) he₁ he₂).1
    let ch₁ := mkTensorChart P₁ P₂ e₁ V₁ U₁ s₁ V₂ U₂ s₂ hV₁o hU₁o hV₂o hU₂o hU₁ hV₁ hs₁ hU₂ hV₂ hs₂
    have hproj_inv : ∀ y', tensorProj P₁ P₂ (ch₁.symm y') = e₁.symm y' := fun y' ↦ by
      show tensorProj P₁ P₂ (if hy : y' ∈ e₁.target ∩ e₁.symm ⁻¹' (U₁ ∩ U₂) then _ else _) = _
      split_ifs with hy
      · exact (hU₁ _ hy.2.1).2
      · exact (P₁.proj_surjective (e₁.symm y')).choose_spec
    refine (hc.mono ?_).congr ?_
    · rintro y ⟨⟨hy1, hy2⟩, hyr⟩
      have hy1' : I.symm y ∈ e₁.target ∩ e₁.symm ⁻¹' (U₁ ∩ U₂) := hy1
      rcases hy2 with ⟨q, ⟨hqS, _, _⟩, hqeq⟩
      refine ⟨⟨hy1'.1, ?_⟩, hyr⟩
      have hpeq : P₁.proj q.1.1 = e₁.symm (I.symm y) := (congrArg (tensorProj P₁ P₂) hqeq).trans (hproj_inv (I.symm y))
      change e₁.symm (I.symm y) ∈ e₂.source; rw [← hpeq]; exact hqS.1
    · rintro y _; change I (e₂ (tensorProj P₁ P₂ (ch₁.symm (I.symm y)))) = I (e₂ (e₁.symm (I.symm y))); rw [hproj_inv]
  have hloc_proj : IsLocalDiffeomorph I I ∞ (tensorProj P₁ P₂) := fun x ↦ by
    classical
    induction x using Quotient.inductionOn' with | h p =>
    obtain ⟨V₁, U₁, s₁, hV₁o, hp₁V₁, hU₁o, hp₁U₁, _, _, hU₁, hV₁, hs₁⟩ := P₁.evenlyCoveredAt p.1.1
    obtain ⟨V₂, U₂, s₂, hV₂o, hp₂V₂, hU₂o, hp₂U₂, _, _, hU₂, hV₂, hs₂⟩ := P₂.evenlyCoveredAt p.1.2
    let e := chartAt H (P₁.proj p.1.1)
    let ch := mkTensorChart P₁ P₂ e V₁ U₁ s₁ V₂ U₂ s₂ hV₁o hU₁o hV₂o hU₂o hU₁ hV₁ hs₁.continuousOn hU₂ hV₂ hs₂.continuousOn
    have hch_mem : ch ∈ IsManifold.maximalAtlas I ∞ (tensorTotal P₁ P₂) :=
      IsManifold.subset_maximalAtlas ⟨e, chart_mem_atlas H _, V₁, U₁, s₁, V₂, U₂, s₂, hV₁o, hU₁o, hV₂o, hU₂o,
        hU₁, hV₁, hs₁.continuousOn, hU₂, hV₂, hs₂.continuousOn, rfl⟩
    let S : Set B := e.source ∩ (U₁ ∩ U₂)
    have hSo : IsOpen S := e.open_source.inter (hU₁o.inter hU₂o)
    let g : B → tensorTotal P₁ P₂ := fun b ↦
      if hb : b ∈ S then Quotient.mk (tensorSetoid P₁ P₂) ⟨(s₁ b, s₂ b), (hU₁ b hb.2.1).2.trans (hU₂ b hb.2.2).2.symm⟩
      else Quotient.mk (tensorSetoid P₁ P₂) p
    refine ⟨{
      toFun := tensorProj P₁ P₂, invFun := g, source := ch.source, target := S
      map_source' := fun _ ⟨q, ⟨hqS, _, _⟩, hqx⟩ ↦ by rw [← hqx]; exact hqS
      map_target' := fun b hb ↦ by
        dsimp only [g]; rw [dif_pos hb]
        exact ⟨⟨(s₁ b, s₂ b), _⟩, ⟨by rw [(hU₁ b hb.2.1).2]; exact hb, (hU₁ b hb.2.1).1, (hU₂ b hb.2.2).1⟩, rfl⟩
      left_inv' := fun _ ⟨q, ⟨hqS, hq1, hq2⟩, hqx⟩ ↦ by
        rw [← hqx]; change g (P₁.proj q.1.1) = _; dsimp only [g]; rw [dif_pos hqS]
        refine Quotient.sound (Or.inl (Subtype.ext (Prod.ext (hV₁ _ hq1).symm ?_)))
        show q.1.2 = s₂ (P₁.proj q.1.1); rw [q.2]; exact (hV₂ _ hq2).symm
      right_inv' := fun b hb ↦ by dsimp only [g]; rw [dif_pos hb]; exact (hU₁ b hb.2.1).2
      open_source := ch.open_source, open_target := hSo
      contMDiffOn_toFun := by
        rw [contMDiffOn_iff_of_mem_maximalAtlas' hch_mem (IsManifold.subset_maximalAtlas (chart_mem_atlas H _))
          subset_rfl (fun _ ⟨q, ⟨hqS, _, _⟩, hqx⟩ ↦ by rw [← hqx]; exact hqS.1)]
        refine contDiffOn_id.congr ?_
        rintro _ ⟨z, hz, rfl⟩
        change I (e (tensorProj P₁ P₂ (ch.symm (I.symm (I (ch z)))))) = I (ch z)
        rw [I.left_inv, ch.left_inv hz]; rfl
      contMDiffOn_invFun := by
        rw [contMDiffOn_iff_of_mem_maximalAtlas' (IsManifold.subset_maximalAtlas (chart_mem_atlas H _)) hch_mem
          inter_subset_left (fun b hb ↦ by
            dsimp only [g]; rw [dif_pos (show b ∈ S from hb)]
            exact ⟨⟨(s₁ b, s₂ b), _⟩, ⟨by rw [(hU₁ b hb.2.1).2]; exact hb, (hU₁ b hb.2.1).1, (hU₂ b hb.2.2).1⟩, rfl⟩)]
        refine contDiffOn_id.congr ?_
        rintro _ ⟨b, hb, rfl⟩
        change I (e (tensorProj P₁ P₂ (g (e.symm (I.symm (I (e b))))))) = I (e b)
        rw [I.left_inv, e.left_inv hb.1]; dsimp only [g]; rw [dif_pos (show b ∈ S from hb)]
        exact congrArg (I ∘ e) (hU₁ b hb.2.1).2 },
      ⟨p, ⟨⟨mem_chart_source H _, hp₁U₁, p.2.symm ▸ hp₂U₂⟩, hp₁V₁, hp₂V₂⟩, rfl⟩, fun _ _ ↦ rfl⟩
  have hproj_md : ContMDiff I I ∞ (tensorProj P₁ P₂) := hloc_proj.contMDiff
  exact
    { Total := tensorTotal P₁ P₂, proj := tensorProj P₁ P₂, isLocalDiffeomorph_proj := hloc_proj
      proj_surjective := fun b ↦
        ⟨Quotient.mk (tensorSetoid P₁ P₂) ⟨((P₁.proj_surjective b).choose, (P₂.proj_surjective b).choose),
          (P₁.proj_surjective b).choose_spec.trans (P₂.proj_surjective b).choose_spec.symm⟩,
          (P₁.proj_surjective b).choose_spec⟩
      deck := tensorDeck P₁ P₂
      contMDiff_deck := fun x ↦ by
        have hproj_d : ∀ y, tensorProj P₁ P₂ (tensorDeck P₁ P₂ y) = tensorProj P₁ P₂ y := fun y ↦ by
          induction y using Quotient.inductionOn' with | h p => exact P₁.proj_deck p.1.1
        obtain ⟨φ, hxφ, hφ_eq⟩ := hloc_proj (tensorDeck P₁ P₂ x)
        have hW : tensorDeck P₁ P₂ ⁻¹' φ.source ∈ 𝓝 x :=
          (φ.open_source.preimage (continuous_tensorDeck P₁ P₂)).mem_nhds hxφ
        have hloc : ContMDiffAt I I ∞ (φ.toPartialEquiv.symm ∘ tensorProj P₁ P₂) x :=
          (φ.contMDiffOn_invFun.contMDiffAt (φ.open_target.mem_nhds (by
            rw [← hproj_d x, hφ_eq hxφ]; exact φ.map_source hxφ))).comp x (hproj_md x)
        exact hloc.congr_of_eventuallyEq (Filter.mem_of_superset hW fun y hy ↦ by
          change tensorDeck P₁ P₂ y = φ.toPartialEquiv.symm (tensorProj P₁ P₂ y)
          rw [← hproj_d y, hφ_eq hy, φ.toPartialEquiv.left_inv hy])
      deck_deck := fun x ↦ by
        induction x using Quotient.inductionOn' with | h p =>
        exact Quotient.sound (Or.inl (Subtype.ext (Prod.ext (P₁.deck_deck _).symm rfl)))
      deck_ne := hdeck_ne
      proj_deck := fun x ↦ by induction x using Quotient.inductionOn' with | h p => exact P₁.proj_deck p.1.1
      fiber_two := hfiber }

/-- If `P₂` admits a continuous section along `f : M → B`, then `(P₁ ⊗ P₂).pullback hf ≃ P₁.pullback hf`. -/
def tensor_pullback_iso_left_of_section {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type u} [TopologicalSpace M]
    [T2Space M] [ChartedSpace HM M] [IsManifold IM ∞ M] [CompactSpace M]
    (P₁ P₂ : SmoothDoubleCover.{u} I B) {f : M → B} (hf : ContMDiff IM I ∞ f)
    (σ : M → P₂.Total) (hσ : Continuous σ) (hσ_proj : ∀ x, P₂.proj (σ x) = f x) :
    SmoothDoubleCoverIso (P₁.pullback hf) ((P₁.tensor P₂).pullback hf) :=
  isoOfContinuousMap
    (fun p ↦ ⟨(p.1.1, Quotient.mk (tensorSetoid P₁ P₂) ⟨(p.1.2, σ p.1.1), p.2.symm.trans (hσ_proj p.1.1).symm⟩), p.2⟩)
    (Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_quotient_mk'.comp (Continuous.subtype_mk
        ((continuous_snd.comp continuous_subtype_val).prodMk (hσ.comp (continuous_fst.comp continuous_subtype_val))) _))) _)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- If `P₁` admits a continuous section on a subset `S ⊆ B` and `P₂.proj ⁻¹' S` is connected,
then `(P₁ ⊗ P₂).proj ⁻¹' S` is connected. -/
lemma tensor_fiber_connected_of_section_left (P₁ P₂ : SmoothDoubleCover.{u} I B) {S : Set B}
    (σ : S → P₁.Total) (hσ : Continuous σ) (hσ_proj : ∀ b : S, P₁.proj (σ b) = b.1)
    (hconn : IsConnected (P₂.proj ⁻¹' S)) :
    IsConnected ((P₁.tensor P₂).proj ⁻¹' S) := by
  let ψ : P₂.proj ⁻¹' S → tensorTotal P₁ P₂ := fun q ↦
    Quotient.mk (tensorSetoid P₁ P₂) ⟨(σ ⟨P₂.proj q.1, q.2⟩, q.1), hσ_proj _⟩
  have hψ : Continuous ψ := continuous_quotient_mk'.comp (Continuous.subtype_mk
    ((hσ.comp (Continuous.subtype_mk (P₂.continuous_proj.comp continuous_subtype_val) fun q ↦ q.2)).prodMk
      continuous_subtype_val) _)
  have himg : Set.range ψ = (P₁.tensor P₂).proj ⁻¹' S := by
    ext x; constructor
    · rintro ⟨q, rfl⟩; show P₁.proj (σ ⟨P₂.proj q.1, q.2⟩) ∈ S; rw [hσ_proj]; exact q.2
    · intro hx; induction x using Quotient.inductionOn' with | h p =>
      have hpS : P₂.proj p.1.2 ∈ S := p.2 ▸ hx
      rcases P₁.fiber_two (σ ⟨P₂.proj p.1.2, hpS⟩) p.1.1 ((hσ_proj _).trans p.2.symm) with h1 | h1
      · exact ⟨⟨p.1.2, hpS⟩, Quotient.sound (Or.inl (Subtype.ext (Prod.ext h1 rfl)))⟩
      · have hpS' : P₂.proj (P₂.deck p.1.2) ∈ S := by rw [P₂.proj_deck]; exact hpS
        exact ⟨⟨P₂.deck p.1.2, hpS'⟩,
          Quotient.sound (Or.inr ⟨by rw [h1]; congr 2; exact Subtype.ext (P₂.proj_deck _).symm,
            (P₂.deck_deck _).symm⟩)⟩
  rw [← himg, ← Set.image_univ]
  have : ConnectedSpace (P₂.proj ⁻¹' S) := isConnected_iff_connectedSpace.mp hconn
  exact isConnected_univ.image ψ hψ.continuousOn

end Tensor

end SmoothDoubleCover

end SymmetryPhysics.Topology.GeometricBordism
