/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.TensorProduct.Associator
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.FilteredDGASpectralSequence

/-!
# First-Quadrant Mod-2 Spectral Sequences and Zeeman's Comparison Theorem

Defines an abstract first-quadrant mod-2 spectral sequence `Mod2SpecSeq` starting at page `E_2`,
morphisms `Mod2SpecSeqMorph`, the canonical bridge `FilteredMod2DGA.toMod2SpecSeq` from
`FilteredDGASS.FilteredMod2DGA`, and proves the base direction of **Zeeman's Comparison Theorem**:

1. **`zeeman_e2_bijective_step`**: if a spectral sequence morphism `f : S₁ → S₂` is bijective on
   `E_2^{p, q}` for all `p < N` and bijective on `E_∞^{p, q}` for all `p + q ≤ N`, then `f` is
   bijective on `E_2^{N, 0}`.
2. **`zeeman_base_bijective`**: if `E_2^{p, q} ≃ₗ B^p ⊗ F^q` compatibly with `f_2 = φ ⊗ ψ`,
   `ψ` is bijective in every degree, `F₁ 0 ≃ₗ ZMod 2`, and `f_∞` is bijective in every bidegree,
   then `φ^p : B₁ p →ₗ B₂ p` is bijective for every `p : ℕ`.
3. **Non-vacuous sanity check**: concrete application of `zeeman_e2_bijective_step` to `sanityDGA`.
-/

noncomputable section

universe u v

namespace SymmetryPhysics.Topology.GeometricBordism.BorelSS

open FilteredDGASS
open scoped TensorProduct

/-! ### 1. Abstract First-Quadrant Mod-2 Spectral Sequences -/

/-- Degree-cast equivalence on a family of `ZMod 2`-modules indexed by `(p, q)`. -/
def bidegCast {E : ℕ → ℕ → Type u}
    [∀ p q, AddCommGroup (E p q)] [∀ p q, Module (ZMod 2) (E p q)]
    {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    E p₁ q₁ ≃ₗ[ZMod 2] E p₂ q₂ := by
  subst hp; subst hq; exact LinearEquiv.refl (ZMod 2) _

@[simp] lemma bidegCast_rfl {E : ℕ → ℕ → Type u}
    [∀ p q, AddCommGroup (E p q)] [∀ p q, Module (ZMod 2) (E p q)]
    (p q : ℕ) (x : E p q) : bidegCast (E := E) rfl rfl x = x := rfl

lemma bidegCast_trans {E : ℕ → ℕ → Type u}
    [∀ p q, AddCommGroup (E p q)] [∀ p q, Module (ZMod 2) (E p q)]
    {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} (hp₁ : p₁ = p₂) (hq₁ : q₁ = q₂) (hp₂ : p₂ = p₃) (hq₂ : q₂ = q₃)
    (x : E p₁ q₁) :
    bidegCast (E := E) hp₂ hq₂ (bidegCast (E := E) hp₁ hq₁ x) =
      bidegCast (E := E) (hp₁.trans hp₂) (hq₁.trans hq₂) x := by
  subst hp₁; subst hq₁; subst hp₂; subst hq₂; rfl

/-- Kernel of the outgoing differential `d_r` at `(p, q)` (equal to `⊤` when `q + 1 < r`). -/
def specSeqKer {E : ℕ → ℕ → ℕ → Type u}
    [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module (ZMod 2) (E r p q)]
    (d : ∀ (r p q : ℕ), r ≤ q + 1 → E r p q →ₗ[ZMod 2] E r (p + r) (q + 1 - r))
    (r p q : ℕ) : Submodule (ZMod 2) (E r p q) :=
  if h : r ≤ q + 1 then LinearMap.ker (d r p q h) else ⊤

/-- Image of the incoming differential `d_r` at `(p, q)` (equal to `⊥` when `p < r` or `r = 0`). -/
def specSeqIm {E : ℕ → ℕ → ℕ → Type u}
    [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module (ZMod 2) (E r p q)]
    (d : ∀ (r p q : ℕ), r ≤ q + 1 → E r p q →ₗ[ZMod 2] E r (p + r) (q + 1 - r))
    (r p q : ℕ) : Submodule (ZMod 2) (E r p q) :=
  if h : r ≤ p ∧ 1 ≤ r then
    LinearMap.range
      ((bidegCast (E := E r) (Nat.sub_add_cancel h.1) (by omega : q + r - 1 + 1 - r = q)).toLinearMap.comp
        (d r (p - r) (q + r - 1) (by omega)))
  else ⊥

/-- Page-`r` homology `ker d_r / im d_r` at `(p, q)`. -/
abbrev specSeqHomology {E : ℕ → ℕ → ℕ → Type u}
    [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module (ZMod 2) (E r p q)]
    (d : ∀ (r p q : ℕ), r ≤ q + 1 → E r p q →ₗ[ZMod 2] E r (p + r) (q + 1 - r))
    (r p q : ℕ) : Type u :=
  specSeqKer d r p q ⧸ Submodule.comap (specSeqKer d r p q).subtype (specSeqIm d r p q)

/-- A first-quadrant mod-2 spectral sequence starting at page `r = 2`, with differentials
`d r p q : E r p q →ₗ E r (p + r) (q + 1 - r)` for `r ≤ q + 1`, page-to-page homology
isomorphisms `succEquiv` for `r ≥ 2`, and finite stabilization `stabilize` to `EInf`. -/
structure Mod2SpecSeq where
  E : ℕ → ℕ → ℕ → Type u
  [instAdd : ∀ r p q, AddCommGroup (E r p q)]
  [instMod : ∀ r p q, Module (ZMod 2) (E r p q)]
  d : ∀ (r p q : ℕ), r ≤ q + 1 → E r p q →ₗ[ZMod 2] E r (p + r) (q + 1 - r)
  d_d : ∀ (r p q : ℕ) (h1 : r ≤ q + 1) (h2 : r ≤ (q + 1 - r) + 1) (x : E r p q),
    d r (p + r) (q + 1 - r) h2 (d r p q h1 x) = 0
  EInf : ℕ → ℕ → Type u
  [instAddInf : ∀ p q, AddCommGroup (EInf p q)]
  [instModInf : ∀ p q, Module (ZMod 2) (EInf p q)]
  stabilize : ∀ (r p q : ℕ), 2 ≤ r → p < r → q + 1 < r → E r p q ≃ₗ[ZMod 2] EInf p q
  succEquiv : ∀ (r p q : ℕ), 2 ≤ r → E (r + 1) p q ≃ₗ[ZMod 2] specSeqHomology d r p q

attribute [instance] Mod2SpecSeq.instAdd Mod2SpecSeq.instMod
  Mod2SpecSeq.instAddInf Mod2SpecSeq.instModInf

namespace Mod2SpecSeq

variable (S : Mod2SpecSeq.{u})

/-- Canonical degree-cast equivalence on `S.E r`. -/
abbrev eCast (r : ℕ) {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    S.E r p₁ q₁ ≃ₗ[ZMod 2] S.E r p₂ q₂ :=
  bidegCast (E := S.E r) hp hq

/-- Kernel of outgoing `d_r` at `(p, q)`. -/
abbrev kerD (r p q : ℕ) : Submodule (ZMod 2) (S.E r p q) := specSeqKer S.d r p q

/-- Image of incoming `d_r` at `(p, q)`. -/
abbrev imD (r p q : ℕ) : Submodule (ZMod 2) (S.E r p q) := specSeqIm S.d r p q

/-- Page-`r` homology `kerD r p q / imD r p q`. -/
abbrev Homology (r p q : ℕ) : Type u := specSeqHomology S.d r p q

lemma imD_le_kerD (r p q : ℕ) : S.imD r p q ≤ S.kerD r p q := by
  unfold imD kerD specSeqIm specSeqKer; split_ifs with hin hout
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hcast : ∀ {p' q' : ℕ} (hp : p' = p) (hq : q' = q) (h' : r ≤ q' + 1) (z : S.E r p' q'),
        S.d r p q hout (bidegCast (E := S.E r) hp hq z) =
          bidegCast (E := S.E r) (congrArg (· + r) hp) (congrArg (fun a => a + 1 - r) hq) (S.d r p' q' h' z) := by
      rintro _ _ rfl rfl _ _; rfl
    rw [hcast (Nat.sub_add_cancel hin.1) (by omega) (by omega), S.d_d, map_zero]
  · exact le_top
  · exact bot_le
  · exact bot_le

lemma mem_imD_iff (r p q : ℕ) (x : S.E r p q) :
    x ∈ S.imD r p q ↔
      x = 0 ∨ ∃ (h : r ≤ p ∧ 1 ≤ r) (u : S.E r (p - r) (q + r - 1)),
        S.eCast r (Nat.sub_add_cancel h.1) (by omega) (S.d r (p - r) (q + r - 1) (by omega) u) = x := by
  unfold imD specSeqIm; split_ifs with h
  · constructor
    · rintro ⟨u, rfl⟩; exact Or.inr ⟨h, u, rfl⟩
    · rintro (rfl | ⟨_, u, rfl⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨u, rfl⟩
  · simp only [Submodule.mem_bot]
    exact ⟨Or.inl, fun hx => hx.elim id fun ⟨h', _⟩ => (h h').elim⟩

lemma mem_kerD_iff (r p q : ℕ) (x : S.E r p q) :
    x ∈ S.kerD r p q ↔ ∀ (h : r ≤ q + 1), S.d r p q h x = 0 := by
  unfold kerD specSeqKer; split_ifs with h
  · exact ⟨fun hx _ => hx, fun hx => hx h⟩
  · exact ⟨fun _ h' => (h h').elim, fun _ => trivial⟩

lemma d_eCast (r : ℕ) {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (hr₁ : r ≤ q₁ + 1) (hr₂ : r ≤ q₂ + 1) (x : S.E r p₁ q₁) :
    S.d r p₂ q₂ hr₂ (S.eCast r hp hq x) =
      S.eCast r (congrArg (· + r) hp) (congrArg (fun a => a + 1 - r) hq) (S.d r p₁ q₁ hr₁ x) := by
  subst hp; subst hq; rfl

end Mod2SpecSeq

/-! ### 2. Morphisms of Mod-2 Spectral Sequences -/

/-- Natural map on page-`r` homology induced by a levelwise chain map. -/
def mapPageHomology {S₁ : Mod2SpecSeq.{u}} {S₂ : Mod2SpecSeq.{v}}
    (map : ∀ r p q, S₁.E r p q →ₗ[ZMod 2] S₂.E r p q)
    (map_d : ∀ r p q (hr : r ≤ q + 1) (x : S₁.E r p q),
      map r (p + r) (q + 1 - r) (S₁.d r p q hr x) = S₂.d r p q hr (map r p q x))
    (r p q : ℕ) : S₁.Homology r p q →ₗ[ZMod 2] S₂.Homology r p q :=
  Submodule.mapQ
    (Submodule.comap (S₁.kerD r p q).subtype (S₁.imD r p q))
    (Submodule.comap (S₂.kerD r p q).subtype (S₂.imD r p q))
    ((map r p q).restrict fun x hx =>
      (S₂.mem_kerD_iff r p q _).mpr fun hr => by
        rw [← map_d r p q hr x, (S₁.mem_kerD_iff r p q x).mp hx hr, map_zero])
    (fun x hx => by
      change map r p q x.1 ∈ S₂.imD r p q
      rcases (S₁.mem_imD_iff r p q x.1).mp hx with hx0 | ⟨h, u, hu⟩
      · rw [hx0, map_zero]; exact (S₂.imD r p q).zero_mem
      · refine (S₂.mem_imD_iff r p q _).mpr (Or.inr ⟨h, map r (p - r) (q + r - 1) u, ?_⟩)
        have hcast : ∀ {p' q' : ℕ} (hp : p' = p) (hq : q' = q) (z : S₁.E r p' q'),
            map r p q (S₁.eCast r hp hq z) = S₂.eCast r hp hq (map r p' q' z) := by
          rintro _ _ rfl rfl _; rfl
        rw [← hu, hcast, map_d])

/-- A morphism of first-quadrant mod-2 spectral sequences starting at `E_2`. -/
structure Mod2SpecSeqMorph (S₁ : Mod2SpecSeq.{u}) (S₂ : Mod2SpecSeq.{v}) where
  map : ∀ (r p q : ℕ), S₁.E r p q →ₗ[ZMod 2] S₂.E r p q
  map_d : ∀ (r p q : ℕ) (hr : r ≤ q + 1) (x : S₁.E r p q),
    map r (p + r) (q + 1 - r) (S₁.d r p q hr x) = S₂.d r p q hr (map r p q x)
  map_succ : ∀ (r p q : ℕ) (hr : 2 ≤ r) (x : S₁.E (r + 1) p q),
    S₂.succEquiv r p q hr (map (r + 1) p q x) =
      mapPageHomology map map_d r p q (S₁.succEquiv r p q hr x)
  mapInf : ∀ (p q : ℕ), S₁.EInf p q →ₗ[ZMod 2] S₂.EInf p q
  map_stabilize : ∀ (r p q : ℕ) (hr : 2 ≤ r) (hp : p < r) (hq : q + 1 < r) (x : S₁.E r p q),
    S₂.stabilize r p q hr hp hq (map r p q x) = mapInf p q (S₁.stabilize r p q hr hp hq x)

namespace Mod2SpecSeqMorph

variable {S₁ : Mod2SpecSeq.{u}} {S₂ : Mod2SpecSeq.{v}} (f : Mod2SpecSeqMorph S₁ S₂)

lemma map_eCast (r : ℕ) {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (x : S₁.E r p₁ q₁) :
    f.map r p₂ q₂ (S₁.eCast r hp hq x) = S₂.eCast r hp hq (f.map r p₁ q₁ x) := by
  subst hp; subst hq; rfl

lemma injective_succ_iff (r p q : ℕ) (hr : 2 ≤ r) :
    Function.Injective (f.map (r + 1) p q) ↔
      Function.Injective (mapPageHomology f.map f.map_d r p q) := by
  have hcomp : ∀ x, S₂.succEquiv r p q hr (f.map (r + 1) p q x) =
      mapPageHomology f.map f.map_d r p q (S₁.succEquiv r p q hr x) := f.map_succ r p q hr
  constructor
  · intro hinj x y hxy
    apply (S₁.succEquiv r p q hr).symm.injective; apply hinj; apply (S₂.succEquiv r p q hr).injective
    rw [hcomp, hcomp, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hxy]
  · intro hinj x y hxy
    exact (S₁.succEquiv r p q hr).injective (hinj (by rw [← hcomp x, ← hcomp y, hxy]))

lemma bijective_succ_iff (r p q : ℕ) (hr : 2 ≤ r) :
    Function.Bijective (f.map (r + 1) p q) ↔
      Function.Bijective (mapPageHomology f.map f.map_d r p q) := by
  have hcomp : ∀ x, S₂.succEquiv r p q hr (f.map (r + 1) p q x) =
      mapPageHomology f.map f.map_d r p q (S₁.succEquiv r p q hr x) := f.map_succ r p q hr
  refine ⟨fun hbij => ⟨(f.injective_succ_iff r p q hr).mp hbij.1, fun y => ?_⟩,
    fun hbij => ⟨(f.injective_succ_iff r p q hr).mpr hbij.1, fun y => ?_⟩⟩
  · obtain ⟨x, hx⟩ := hbij.2 ((S₂.succEquiv r p q hr).symm y)
    exact ⟨S₁.succEquiv r p q hr x, by rw [← hcomp x, hx, LinearEquiv.apply_symm_apply]⟩
  · obtain ⟨x, hx⟩ := hbij.2 (S₂.succEquiv r p q hr y)
    refine ⟨(S₁.succEquiv r p q hr).symm x, (S₂.succEquiv r p q hr).injective ?_⟩
    rw [hcomp, LinearEquiv.apply_symm_apply, hx]

lemma bijective_of_stabilize (r p q : ℕ) (hr : 2 ≤ r) (hp : p < r) (hq : q + 1 < r) :
    Function.Bijective (f.map r p q) ↔ Function.Bijective (f.mapInf p q) := by
  refine ⟨fun hbij => ⟨fun x y hxy => (S₁.stabilize r p q hr hp hq).symm.injective <| hbij.1 <|
      (S₂.stabilize r p q hr hp hq).injective (by
        rw [f.map_stabilize r p q hr hp hq, f.map_stabilize r p q hr hp hq,
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hxy]),
    fun y => let ⟨x, hx⟩ := hbij.2 ((S₂.stabilize r p q hr hp hq).symm y)
      ⟨S₁.stabilize r p q hr hp hq x, by rw [← f.map_stabilize r p q hr hp hq x, hx, LinearEquiv.apply_symm_apply]⟩⟩,
    fun hbij => ⟨fun x y hxy => (S₁.stabilize r p q hr hp hq).injective <| hbij.1
      (by rw [← f.map_stabilize r p q hr hp hq x, ← f.map_stabilize r p q hr hp hq y, hxy]),
    fun y => let ⟨x, hx⟩ := hbij.2 (S₂.stabilize r p q hr hp hq y)
      ⟨(S₁.stabilize r p q hr hp hq).symm x, (S₂.stabilize r p q hr hp hq).injective (by
        rw [f.map_stabilize r p q hr hp hq, LinearEquiv.apply_symm_apply, hx])⟩⟩⟩

/-! ### 3. Elementary Homological Diagram-Chase Lemmas -/

private lemma homology_injective (r p q : ℕ)
    (hmid : Function.Injective (f.map r p q))
    (hin : r ≤ p → 1 ≤ r → Function.Surjective (f.map r (p - r) (q + r - 1))) :
    Function.Injective (mapPageHomology f.map f.map_d r p q) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  refine Quotient.inductionOn' z (fun x hx => ?_) hz
  have hmem : f.map r p q x.1 ∈ S₂.imD r p q :=
    (Submodule.Quotient.mk_eq_zero (Submodule.comap (S₂.kerD r p q).subtype (S₂.imD r p q))).mp hx
  refine (Submodule.Quotient.mk_eq_zero (Submodule.comap (S₁.kerD r p q).subtype (S₁.imD r p q))).mpr ?_
  change x.1 ∈ S₁.imD r p q
  rcases (S₂.mem_imD_iff r p q _).mp hmem with h0 | ⟨h, u, hu⟩
  · have hx0 : x.1 = 0 := hmid (by rw [h0, map_zero])
    rw [hx0]; exact (S₁.imD r p q).zero_mem
  · obtain ⟨u', rfl⟩ := hin h.1 h.2 u
    refine (S₁.mem_imD_iff r p q x.1).mpr (Or.inr ⟨h, u', hmid ?_⟩)
    rw [f.map_eCast, f.map_d, hu]

private lemma homology_surjective (r p q : ℕ)
    (hmid : Function.Surjective (f.map r p q))
    (hout : r ≤ q + 1 → Function.Injective (f.map r (p + r) (q + 1 - r))) :
    Function.Surjective (mapPageHomology f.map f.map_d r p q) := by
  intro z
  refine Quotient.inductionOn' z fun y => ?_
  obtain ⟨x, hx⟩ := hmid y.1
  have hxker : x ∈ S₁.kerD r p q := (S₁.mem_kerD_iff r p q x).mpr fun hr =>
    hout hr (by rw [f.map_d r p q hr x, hx, (S₂.mem_kerD_iff r p q y.1).mp y.2 hr, map_zero])
  refine ⟨Submodule.Quotient.mk ⟨x, hxker⟩, ?_⟩
  change Submodule.Quotient.mk ⟨f.map r p q x, _⟩ = Submodule.Quotient.mk y
  congr 1; exact Subtype.ext hx

private lemma surjective_of_succ_surjective_of_no_out (r p q : ℕ) (hr : 2 ≤ r) (hq : q + 1 < r)
    (hsucc : Function.Surjective (f.map (r + 1) p q))
    (hin : r ≤ p → 1 ≤ r → Function.Surjective (f.map r (p - r) (q + r - 1))) :
    Function.Surjective (f.map r p q) := by
  have hHsurj : Function.Surjective (mapPageHomology f.map f.map_d r p q) := by
    intro z
    obtain ⟨w, hw⟩ := hsucc ((S₂.succEquiv r p q hr).symm z)
    exact ⟨S₁.succEquiv r p q hr w, by rw [← f.map_succ r p q hr w, hw, LinearEquiv.apply_symm_apply]⟩
  intro y
  have hyker : y ∈ S₂.kerD r p q := by simp [Mod2SpecSeq.kerD, specSeqKer, not_le.mpr hq]
  obtain ⟨z, hz⟩ := hHsurj (Submodule.Quotient.mk ⟨y, hyker⟩)
  refine Quotient.inductionOn' z (fun x hx => ?_) hz
  have hdiff : f.map r p q x.1 - y ∈ S₂.imD r p q :=
    (Submodule.Quotient.eq (Submodule.comap (S₂.kerD r p q).subtype (S₂.imD r p q))).mp hx
  rcases (S₂.mem_imD_iff r p q _).mp hdiff with h0 | ⟨h, u, hu⟩
  · exact ⟨x.1, sub_eq_zero.mp h0⟩
  · obtain ⟨u', rfl⟩ := hin h.1 h.2 u
    refine ⟨x.1 - S₁.eCast r (Nat.sub_add_cancel h.1) (by omega)
      (S₁.d r (p - r) (q + r - 1) (by omega) u'), ?_⟩
    rw [map_sub, f.map_eCast, f.map_d, hu, sub_sub_cancel]

private lemma bijective_of_backwards_edge (N r : ℕ) (hr2 : 2 ≤ r) (_ : r ≤ N)
    (hsrc_bij : Function.Bijective (f.map r (N - r) (r - 1)))
    (hsrc_succ_surj : Function.Surjective (f.map (r + 1) (N - r) (r - 1)))
    (hsrc_in_surj : r ≤ N - r → 1 ≤ r → Function.Surjective (f.map r (N - r - r) (r - 1 + r - 1)))
    (htgt_succ_bij : Function.Bijective (f.map (r + 1) N 0)) :
    Function.Bijective (f.map r N 0) := by
  have hrq : ¬ r ≤ 0 + 1 := by omega
  have hHtgt : Function.Bijective (mapPageHomology f.map f.map_d r N 0) :=
    (f.bijective_succ_iff r N 0 hr2).mp htgt_succ_bij
  have hHsrc_surj : Function.Surjective (mapPageHomology f.map f.map_d r (N - r) (r - 1)) := by
    intro z
    obtain ⟨w, hw⟩ := hsrc_succ_surj ((S₂.succEquiv r (N - r) (r - 1) hr2).symm z)
    exact ⟨S₁.succEquiv r (N - r) (r - 1) hr2 w, by
      rw [← f.map_succ r (N - r) (r - 1) hr2 w, hw, LinearEquiv.apply_symm_apply]⟩
  have hker_surj : ∀ y : S₂.kerD r (N - r) (r - 1),
      ∃ x : S₁.kerD r (N - r) (r - 1), f.map r (N - r) (r - 1) x.1 = y.1 := by
    intro y
    obtain ⟨z, hz⟩ := hHsrc_surj (Submodule.Quotient.mk y)
    refine Quotient.inductionOn' z (fun x hx => ?_) hz
    have hdiff : f.map r (N - r) (r - 1) x.1 - y.1 ∈ S₂.imD r (N - r) (r - 1) :=
      (Submodule.Quotient.eq (Submodule.comap (S₂.kerD r (N - r) (r - 1)).subtype
        (S₂.imD r (N - r) (r - 1)))).mp hx
    rcases (S₂.mem_imD_iff r (N - r) (r - 1) _).mp hdiff with h0 | ⟨h, u, hu⟩
    · exact ⟨x, sub_eq_zero.mp h0⟩
    · obtain ⟨u', rfl⟩ := hsrc_in_surj h.1 h.2 u
      have hq' : r - 1 + r - 1 + 1 - r = r - 1 := by omega
      have hr' : r ≤ r - 1 + r - 1 + 1 := by omega
      let d1 : S₁.E r (N - r) (r - 1) := S₁.eCast r (Nat.sub_add_cancel h.1) hq'
        (S₁.d r (N - r - r) (r - 1 + r - 1) hr' u')
      have hd1_ker : d1 ∈ S₁.kerD r (N - r) (r - 1) :=
        S₁.imD_le_kerD r (N - r) (r - 1)
          ((S₁.mem_imD_iff r (N - r) (r - 1) d1).mpr (Or.inr ⟨h, u', rfl⟩))
      refine ⟨⟨x.1 - d1, sub_mem x.2 hd1_ker⟩, ?_⟩
      rw [map_sub, f.map_eCast, f.map_d, hu, sub_sub_cancel]
  constructor
  · rw [injective_iff_map_eq_zero]; intro x hx
    have hxker : x ∈ S₁.kerD r N 0 := by simp [Mod2SpecSeq.kerD, specSeqKer, hrq]
    have hqx : mapPageHomology f.map f.map_d r N 0 (Submodule.Quotient.mk ⟨x, hxker⟩) = 0 := by
      refine (Submodule.Quotient.mk_eq_zero
        (Submodule.comap (S₂.kerD r N 0).subtype (S₂.imD r N 0))).mpr ?_
      change f.map r N 0 x ∈ S₂.imD r N 0
      rw [hx]; exact (S₂.imD r N 0).zero_mem
    have hqx0 : (Submodule.Quotient.mk ⟨x, hxker⟩ : S₁.Homology r N 0) = 0 :=
      hHtgt.1 (hqx.trans (map_zero _).symm)
    have hx_im : x ∈ S₁.imD r N 0 :=
      (Submodule.Quotient.mk_eq_zero (Submodule.comap (S₁.kerD r N 0).subtype (S₁.imD r N 0))).mp hqx0
    rcases (S₁.mem_imD_iff r N 0 x).mp hx_im with h0 | ⟨h, u, rfl⟩
    · exact h0
    · have hdu0 : S₂.d r (N - r) (0 + r - 1) (by omega) (f.map r (N - r) (0 + r - 1) u) = 0 := by
        apply (S₂.eCast r (Nat.sub_add_cancel h.1) (by omega : 0 + r - 1 + 1 - r = 0)).injective
        rw [map_zero, ← f.map_d, ← f.map_eCast]; exact hx
      have h0r : (0 + r - 1 : ℕ) = r - 1 := by omega
      let u2 : S₂.E r (N - r) (r - 1) := S₂.eCast r rfl h0r (f.map r (N - r) (0 + r - 1) u)
      have hu2_ker : u2 ∈ S₂.kerD r (N - r) (r - 1) := by
        rw [Mod2SpecSeq.mem_kerD_iff]; intro hr'
        rw [S₂.d_eCast r rfl h0r (by omega) hr', hdu0, map_zero]
      obtain ⟨w, hw⟩ := hker_surj ⟨u2, hu2_ker⟩
      have hu_eq : S₁.eCast r rfl h0r u = w.1 :=
        hsrc_bij.1 (by rw [f.map_eCast r rfl h0r u, hw])
      have hu_d0 : S₁.d r (N - r) (0 + r - 1) (by omega) u = 0 := by
        have h1 := S₁.d_eCast r rfl h0r (by omega) (by omega) u
        rw [hu_eq, (S₁.mem_kerD_iff r (N - r) (r - 1) w.1).mp w.2 (by omega)] at h1
        exact (S₁.eCast r rfl _).injective (by rw [map_zero, ← h1])
      rw [hu_d0, map_zero]
  · exact f.surjective_of_succ_surjective_of_no_out r N 0 hr2 (by omega) htgt_succ_bij.2
      (fun _ _ => by
        have h0r : (0 + r - 1 : ℕ) = r - 1 := by omega
        intro y
        obtain ⟨x, hx⟩ := hsrc_bij.2 (S₂.eCast r rfl h0r y)
        refine ⟨S₁.eCast r rfl h0r.symm x, (S₂.eCast r rfl h0r).injective ?_⟩
        rw [← f.map_eCast, bidegCast_trans, bidegCast_rfl, hx])

/-! ### 4. Zeeman's Comparison Theorem (Base Direction) -/

/-- **Zeeman Comparison Step:** if `f : S₁ → S₂` is bijective on `E_2^{p, q}` for all `p < N`
and bijective on `E_∞^{p, q}` for all `p + q ≤ N`, then `f` is bijective on `E_2^{N, 0}`. -/
theorem zeeman_e2_bijective_step (N : ℕ)
    (hE2 : ∀ p q, p < N → Function.Bijective (f.map 2 p q))
    (hInf : ∀ p q, p + q ≤ N → Function.Bijective (f.mapInf p q)) :
    Function.Bijective (f.map 2 N 0) := by
  by_cases hN2 : N < 2
  · exact (f.bijective_of_stabilize 2 N 0 le_rfl hN2 (by omega)).mpr (hInf N 0 (by omega))
  · push Not at hN2
    have hfwd : ∀ (k : ℕ),
        (∀ p q, p + q + 2 ≤ N → Function.Bijective (f.map (k + 2) p q)) ∧
        (∀ p q, p + q + 1 = N → Function.Injective (f.map (k + 2) p q)) ∧
        (∀ p q, p + q + 1 = N → k + 2 ≤ q + 1 → Function.Bijective (f.map (k + 2) p q)) ∧
        (∀ p q, p + q = N → 1 ≤ q → Function.Injective (f.map (k + 2) p q)) := by
      intro k; induction k with
      | zero =>
        exact ⟨fun p q h => hE2 p q (by omega), fun p q h => (hE2 p q (by omega)).1,
          fun p q h _ => hE2 p q (by omega), fun p q h hq => (hE2 p q (by omega)).1⟩
      | succ k ih =>
        rcases ih with ⟨hI, hIIa, hIIb, hIII⟩
        have hr2 : 2 ≤ k + 2 := by omega
        refine ⟨fun p q h => (f.bijective_succ_iff (k + 2) p q hr2).mpr
            ⟨f.homology_injective (k + 2) p q (hI p q h).1 (fun _ _ => (hI _ _ (by omega)).2),
             f.homology_surjective (k + 2) p q (hI p q h).2 (fun _ => by
               by_cases hlt : p + q + 3 ≤ N; exact (hI _ _ (by omega)).1; exact hIIa _ _ (by omega))⟩,
          fun p q h => (f.injective_succ_iff (k + 2) p q hr2).mpr
            (f.homology_injective (k + 2) p q (hIIa p q h) (fun _ _ => (hI _ _ (by omega)).2)),
          fun p q h hq => (f.bijective_succ_iff (k + 2) p q hr2).mpr
            ⟨f.homology_injective (k + 2) p q (hIIa p q h) (fun _ _ => (hI _ _ (by omega)).2),
             f.homology_surjective (k + 2) p q (hIIb p q h (by omega)).2 (fun _ => hIII _ _ (by omega) (by omega))⟩,
          fun p q h hq => (f.injective_succ_iff (k + 2) p q hr2).mpr
            (f.homology_injective (k + 2) p q (hIII p q h hq) (fun _ _ => (hIIb _ _ (by omega) (by omega)).2))⟩
    have hI : ∀ r p q, 2 ≤ r → p + q + 2 ≤ N → Function.Bijective (f.map r p q) := fun r p q hr h => by
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩; exact (hfwd k).1 p q h
    have hIIb : ∀ r p q, 2 ≤ r → p + q + 1 = N → r ≤ q + 1 → Function.Bijective (f.map r p q) :=
      fun r p q hr h hq => by obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩; exact (hfwd k).2.2.1 p q h hq
    have hback1 : ∀ (r : ℕ), 2 ≤ r → r ≤ N → Function.Surjective (f.map (r + 1) (N - r) (r - 1)) := by
      intro r hr2 hrN
      have aux : ∀ k, r + 1 ≤ N + 1 - k → Function.Surjective (f.map (N + 1 - k) (N - r) (r - 1)) := by
        intro k; induction k with
        | zero =>
          intro _; exact ((f.bijective_of_stabilize (N + 1) (N - r) (r - 1) (by omega) (by omega) (by omega)).mpr
            (hInf (N - r) (r - 1) (by omega))).2
        | succ k ih =>
          intro hs
          have hstep : N + 1 - (k + 1) + 1 = N + 1 - k := by omega
          have hih : Function.Surjective (f.map (N + 1 - (k + 1) + 1) (N - r) (r - 1)) := by
            rw [hstep]; exact ih (by omega)
          exact f.surjective_of_succ_surjective_of_no_out (N + 1 - (k + 1)) (N - r) (r - 1)
            (by omega) (by omega) hih (fun hp _ => (hI _ _ _ (by omega) (by omega)).2)
      have heq : N + 1 - (N - r) = r + 1 := by omega
      rw [← heq]; exact aux (N - r) (by omega)
    have hback2 : ∀ k, 2 ≤ N + 1 - k → Function.Bijective (f.map (N + 1 - k) N 0) := by
      intro k; induction k with
      | zero =>
        intro _; exact (f.bijective_of_stabilize (N + 1) N 0 (by omega) (by omega) (by omega)).mpr
          (hInf N 0 (by omega))
      | succ k ih =>
        intro hr2
        have hstep : N + 1 - (k + 1) + 1 = N + 1 - k := by omega
        have hih : Function.Bijective (f.map (N + 1 - (k + 1) + 1) N 0) := by
          rw [hstep]; exact ih (by omega)
        let r := N + 1 - (k + 1)
        exact f.bijective_of_backwards_edge N r hr2 (by omega)
          (hIIb r (N - r) (r - 1) hr2 (by omega) (by omega))
          (hback1 r hr2 (by omega))
          (fun hp _ => (hI r _ _ hr2 (by omega)).2) hih
    exact Eq.mp (congrArg (fun t => Function.Bijective (f.map t N 0))
      (show N + 1 - (N - 1) = 2 by omega)) (hback2 (N - 1) (by omega))

/-- **Zeeman Comparison Theorem (base direction):** if `S₁.E 2 p q ≃ₗ B₁ p ⊗ F₁ q` and
`S₂.E 2 p q ≃ₗ B₂ p ⊗ F₂ q` compatibly with `f.map 2 = φ ⊗ ψ`, `ψ q` is bijective for all `q`,
`F₁ 0 ≃ₗ ZMod 2`, and `f.mapInf p q` is bijective for all `p, q`, then `φ p` is bijective for all `p`. -/
theorem zeeman_base_bijective
    {B₁ F₁ : ℕ → Type u} {B₂ F₂ : ℕ → Type v}
    [∀ p, AddCommGroup (B₁ p)] [∀ p, Module (ZMod 2) (B₁ p)]
    [∀ q, AddCommGroup (F₁ q)] [∀ q, Module (ZMod 2) (F₁ q)]
    [∀ p, AddCommGroup (B₂ p)] [∀ p, Module (ZMod 2) (B₂ p)]
    [∀ q, AddCommGroup (F₂ q)] [∀ q, Module (ZMod 2) (F₂ q)]
    (e₁ : ∀ p q, S₁.E 2 p q ≃ₗ[ZMod 2] B₁ p ⊗[ZMod 2] F₁ q)
    (e₂ : ∀ p q, S₂.E 2 p q ≃ₗ[ZMod 2] B₂ p ⊗[ZMod 2] F₂ q)
    (φ : ∀ p, B₁ p →ₗ[ZMod 2] B₂ p)
    (ψ : ∀ q, F₁ q →ₗ[ZMod 2] F₂ q)
    (h2 : ∀ p q (x : S₁.E 2 p q), e₂ p q (f.map 2 p q x) = TensorProduct.map (φ p) (ψ q) (e₁ p q x))
    (hψ : ∀ q, Function.Bijective (ψ q))
    (eF0 : F₁ 0 ≃ₗ[ZMod 2] ZMod 2)
    (hInf : ∀ p q, Function.Bijective (f.mapInf p q)) :
    ∀ p, Function.Bijective (φ p) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hE2 : ∀ p q, p < N → Function.Bijective (f.map 2 p q) := fun p q hp => by
      let eqφ : B₁ p ≃ₗ[ZMod 2] B₂ p := LinearEquiv.ofBijective (φ p) (ih p hp)
      let eqψ : F₁ q ≃ₗ[ZMod 2] F₂ q := LinearEquiv.ofBijective (ψ q) (hψ q)
      have hmap : f.map 2 p q = ((e₂ p q).symm.toLinearMap.comp
          (TensorProduct.congr eqφ eqψ).toLinearMap).comp (e₁ p q).toLinearMap := by
        ext x; apply (e₂ p q).injective
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, h2 p q x]
        rfl
      rw [hmap]
      exact ((e₂ p q).symm.bijective.comp (TensorProduct.congr eqφ eqψ).bijective).comp (e₁ p q).bijective
    have hN0 : Function.Bijective (f.map 2 N 0) := f.zeeman_e2_bijective_step N hE2 (fun p q _ => hInf p q)
    have hTM : Function.Bijective (TensorProduct.map (φ N) (ψ 0)) := by
      have hmap : TensorProduct.map (φ N) (ψ 0) =
          ((e₂ N 0).toLinearMap.comp (f.map 2 N 0)).comp (e₁ N 0).symm.toLinearMap := by
        ext x; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h2 N 0, LinearEquiv.apply_symm_apply]
      rw [hmap]
      exact ((e₂ N 0).bijective.comp hN0).comp (e₁ N 0).symm.bijective
    let eqψ0 : F₁ 0 ≃ₗ[ZMod 2] F₂ 0 := LinearEquiv.ofBijective (ψ 0) (hψ 0)
    let r₁ : B₁ N ⊗[ZMod 2] F₁ 0 ≃ₗ[ZMod 2] B₁ N :=
      (TensorProduct.congr (LinearEquiv.refl (ZMod 2) (B₁ N)) eF0).trans (TensorProduct.rid (ZMod 2) (B₁ N))
    let r₂ : B₂ N ⊗[ZMod 2] F₂ 0 ≃ₗ[ZMod 2] B₂ N :=
      (TensorProduct.congr (LinearEquiv.refl (ZMod 2) (B₂ N)) (eqψ0.symm.trans eF0)).trans
        (TensorProduct.rid (ZMod 2) (B₂ N))
    have hφ : φ N = (r₂.toLinearMap.comp (TensorProduct.map (φ N) (ψ 0))).comp r₁.symm.toLinearMap := by
      ext b
      change φ N b = r₂ (TensorProduct.map (φ N) (ψ 0) (b ⊗ₜ[ZMod 2] eF0.symm 1))
      simp [r₂, eqψ0]
    rw [hφ]
    exact (r₂.bijective.comp hTM).comp r₁.symm.bijective

end Mod2SpecSeqMorph

/-! ### 5. Bridge from `FilteredMod2DGA` to `Mod2SpecSeq` -/

namespace FilteredDGABridge

private lemma dga_pageCast_eq_bidegCast (C : FilteredMod2DGA.{u}) (r : ℕ)
    {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (x : C.E r p₁ q₁) :
    C.pageCast r hp (by omega : p₁ + q₁ = p₂ + q₂) x = bidegCast (E := C.E r) hp hq x := by
  subst hp; subst hq; rfl

private lemma dga_ker_eq (C : FilteredMod2DGA.{u}) (r p q : ℕ) :
    LinearMap.ker (C.diff r p (p + q)) = specSeqKer (E := C.E) C.dPage r p q := by
  unfold specSeqKer; split_ifs with h
  · ext x; simp [FilteredMod2DGA.dPage]
  · rw [eq_top_iff]; intro x _; rw [LinearMap.mem_ker]
    refine Quotient.inductionOn' (C.diff r p (p + q) x) fun z => ?_
    change C.pageMk r (p + r) (p + q + 1) z = 0; rw [C.pageMk_eq_zero_iff]
    rw [C.eq_zero_of_mem_F_of_lt (by omega) z.2.1]; exact (C.denom r (p + r) (p + q + 1)).zero_mem

private lemma dga_incomingRange_eq (C : FilteredMod2DGA.{u}) (r p q : ℕ) (hr : 2 ≤ r) :
    C.incomingRange r p (p + q) = specSeqIm (E := C.E) C.dPage r p q := by
  unfold FilteredMod2DGA.incomingRange specSeqIm
  by_cases hp : r ≤ p
  · have h1 : r ≤ p ∧ 1 ≤ p + q := ⟨hp, by omega⟩
    have h2 : r ≤ p ∧ 1 ≤ r := ⟨hp, by omega⟩
    rw [dif_pos h1, dif_pos h2]
    ext y; simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have heq_deg : p - r + (q + r - 1) = p + q - 1 := by omega
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨C.pageCast r rfl heq_deg.symm x, ?_⟩
      rw [← dga_pageCast_eq_bidegCast C r (Nat.sub_add_cancel h2.1) (by omega)]
      refine Quotient.inductionOn' x fun z => ?_
      change C.pageCast r _ _ (C.pageCast r _ _ (C.diff r _ _ (C.pageCast r _ _ (C.pageMk r _ _ z)))) =
        C.pageCast r _ _ (C.diff r _ _ (C.pageMk r _ _ z))
      simp only [FilteredMod2DGA.pageCast_mk, FilteredMod2DGA.diff_mk]
      congr 1; apply Subtype.ext; change C.castA _ (C.castA _ (C.d _ (C.castA _ z.1))) = C.castA _ (C.d _ z.1)
      rw [C.castA_d, C.castA_trans, C.castA_trans]
    · rintro ⟨x, rfl⟩
      refine ⟨C.pageCast r rfl heq_deg x, ?_⟩
      rw [← dga_pageCast_eq_bidegCast C r (Nat.sub_add_cancel h2.1) (by omega)]
      refine Quotient.inductionOn' x fun z => ?_
      change C.pageCast r _ _ (C.diff r _ _ (C.pageCast r _ _ (C.pageMk r _ _ z))) =
        C.pageCast r _ _ (C.pageCast r _ _ (C.diff r _ _ (C.pageMk r _ _ z)))
      simp only [FilteredMod2DGA.pageCast_mk, FilteredMod2DGA.diff_mk]
      congr 1; apply Subtype.ext; change C.castA _ (C.d _ (C.castA _ z.1)) = C.castA _ (C.castA _ (C.d _ z.1))
      rw [C.castA_d, C.castA_trans, C.castA_trans]
  · rw [dif_neg (fun h => hp h.1), dif_neg (fun h => hp h.1)]

/-- Canonical first-quadrant mod-2 spectral sequence associated to any `C : FilteredMod2DGA`. -/
def toMod2SpecSeq (C : FilteredMod2DGA.{u}) : Mod2SpecSeq.{u} where
  E r p q := C.E r p q
  instAdd _ _ _ := inferInstance
  instMod _ _ _ := inferInstance
  d r p q hr := C.dPage r p q hr
  d_d r p q h1 h2 x := by
    refine Quotient.inductionOn' x fun z => ?_
    change C.pageCast r rfl _ (C.diff r (p + r) _
      (C.pageCast r rfl _ (C.diff r p (p + q) (C.pageMk r p (p + q) z)))) = 0
    simp only [FilteredMod2DGA.diff_mk, FilteredMod2DGA.pageCast_mk, C.pageMk_eq_zero_iff]
    rw [C.castA_d, C.d_d, map_zero, map_zero]
    exact (C.denom r (p + r + r) _).zero_mem
  EInf p q := C.AssocGraded p q
  instAddInf _ _ := inferInstance
  instModInf _ _ := inferInstance
  stabilize r p q _ hp hq := C.convergenceEquiv hp hq
  succEquiv r p q hr :=
    (C.pageSuccEquiv r p (p + q)).trans <|
      Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (dga_ker_eq C r p q)) <| by
        ext ⟨y, hy⟩
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
          dga_incomingRange_eq C r p q hr]
        exact ⟨fun ⟨⟨z, _⟩, hz, hzy⟩ => by have : z = y := Subtype.ext_iff.mp hzy; rwa [← this],
          fun hy' => ⟨⟨y, (dga_ker_eq C r p q).symm ▸ hy⟩, hy', rfl⟩⟩

/-- Identity morphism on any `Mod2SpecSeq`. -/
def idMorph (S : Mod2SpecSeq.{u}) : Mod2SpecSeqMorph S S where
  map _ _ _ := LinearMap.id
  map_d _ _ _ _ _ := rfl
  map_succ r p q hr x := by
    refine Quotient.inductionOn' (S.succEquiv r p q hr x) fun _ => rfl
  mapInf _ _ := LinearMap.id
  map_stabilize _ _ _ _ _ _ _ := rfl

end FilteredDGABridge

/-! ### 6. Concrete Non-Vacuous Sanity Check -/

/-- Non-vacuous sanity check: `zeeman_e2_bijective_step` applied to `toMod2SpecSeq sanityDGA`
verifies `E_2^{2, 0}` bijectivity while `sanityDGA` has a genuinely nonzero `d_2 : E_2^{0, 1} → E_2^{2, 0}`. -/
theorem zeeman_sanityDGA_check :
    Function.Bijective ((FilteredDGABridge.idMorph (FilteredDGABridge.toMod2SpecSeq sanityDGA)).map 2 2 0) ∧
    ∃ x : (FilteredDGABridge.toMod2SpecSeq sanityDGA).E 2 0 1,
      (FilteredDGABridge.toMod2SpecSeq sanityDGA).d 2 0 1 (by omega) x ≠ 0 := by
  refine ⟨(FilteredDGABridge.idMorph _).zeeman_e2_bijective_step 2
      (fun _ _ _ => Function.bijective_id) (fun _ _ _ => Function.bijective_id), ?_⟩
  rcases sanityDGA_d2_nonzero with ⟨x, hx⟩
  refine ⟨x, fun h0 => hx ?_⟩
  change (sanityDGA.pageCast 2 rfl rfl (sanityDGA.diff 2 0 1 x)) = 0 at h0
  simpa using h0

end SymmetryPhysics.Topology.GeometricBordism.BorelSS
