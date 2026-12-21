/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4MultiPlaqCorr
import EverythingIsALie.LatticeGauge.SUN.D4SiteReflection

/-!
# General Finite-Link-Support Continuous Local Observables, Covering Plaquettes & Symmetries

Establishes the full commutative unital `ℂ`-`∗`-algebra `LocalLinkObs N` of finite-link-support
continuous local observables on ambient `ℤ⁴` `SU(N)` gauge configurations (`LinkZ4 → CompactSU N`)
for all `N : ℕ`:

1. **Link Metrics & Plaquette Covering (`coverPlaqOfLink`, `coverPlaqsOfLinks`):** Covers any
   finite link set `E : Finset LinkZ4` by a finite plaquette set `P` with `|P| ≤ |E|` that
   preserves base sites, positive-time support, `ℤ⁴` translations, site-plane time reflection,
   and both 4D `ℓ∞` and Euclidean-time set distances identically.
2. **Commutative `ℂ`-`∗`-Algebra `LocalLinkObs N`:** Realized as a native Mathlib
   `StarSubalgebra ℂ ((LinkZ4 → CompactSU N) → ℂ)` (automatically bounded by compactness of
   `CompactSU N`), with `SupportedOn`, `supp`, `cont_ext`, `cont_box`, and `bound`.
3. **Ambient `ℤ⁴` Translations & Site-Plane Time Reflection:** Defines `shiftLocalLinkObs w`,
   linear reflection `reflectConfigObs`, and antilinear OS reflection `osReflectObs` with full
   algebraic, support, and involution laws.
-/

namespace EverythingIsALie.LatticeGauge.SUND4OSBulk
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.LatticeGauge.Z2D4 Filter Topology MeasureTheory
open EverythingIsALie.LatticeGauge.SUND4Coupled EverythingIsALie.LatticeGauge.SUND4Bulk
open EverythingIsALie.LatticeGauge.SU2D4Bulk (shiftSiteZ4 plaqSetEdgesZ4)
open EverythingIsALie.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4 DirPair4 PlaqZ4 stepZ4 plaqEdgesZ4)
noncomputable section

/-! ### 1. Link Metrics, Shifts, Time Reflection & Distance-Preserving Plaquette Covering -/

/-- Ambient `ℤ⁴` translation of a lattice link `e = (μ, v)` by `w : SiteZ4`. -/
def shiftLinkZ4 (w : SiteZ4) (e : LinkZ4) : LinkZ4 := (e.1, shiftSiteZ4 w e.2)

@[simp] lemma shiftLinkZ4_zero (e : LinkZ4) : shiftLinkZ4 0 e = e :=
  Prod.ext rfl (funext fun ρ => by simp [shiftLinkZ4, shiftSiteZ4])

lemma shiftLinkZ4_add (w₁ w₂ : SiteZ4) (e : LinkZ4) :
    shiftLinkZ4 w₁ (shiftLinkZ4 w₂ e) = shiftLinkZ4 (fun ρ => w₁ ρ + w₂ ρ) e :=
  Prod.ext rfl (funext fun ρ => by simp only [shiftLinkZ4, shiftSiteZ4]; ring)

lemma shiftLinkZ4_injective (w : SiteZ4) : Function.Injective (shiftLinkZ4 w) := fun e₁ e₂ h => by
  have h1 := congrArg (shiftLinkZ4 (fun ρ => -(w ρ))) h
  have hInv : ∀ e, shiftLinkZ4 (fun ρ => -(w ρ)) (shiftLinkZ4 w e) = e := fun e => by
    rw [shiftLinkZ4_add, show (fun ρ => -(w ρ) + w ρ) = (0 : SiteZ4) from funext fun ρ => by simp, shiftLinkZ4_zero]
  rwa [hInv, hInv] at h1

lemma timeReflectLink_invol (e : LinkZ4) : timeReflectLink (timeReflectLink e) = e := by
  rcases e with ⟨μ, v⟩; by_cases h : μ = 3
  · subst h; simp only [timeReflectLink, ↓reduceIte]
    exact Prod.ext rfl (funext fun ρ => by by_cases h3 : ρ = 3 <;> simp [h3])
  · simp only [timeReflectLink, h, ↓reduceIte]
    exact Prod.ext rfl (timeReflectSite_invol v)

lemma timeReflectLink_fst (e : LinkZ4) : (timeReflectLink e).1 = e.1 := by
  rcases e with ⟨μ, v⟩; by_cases h : μ = 3
  · subst h; simp [timeReflectLink]
  · simp [timeReflectLink, h]

lemma timeReflectLink_injective : Function.Injective timeReflectLink :=
  Function.Involutive.injective timeReflectLink_invol

/-- Ambient 4D `ℓ∞` distance and Euclidean time separation between two links. -/
def linkDistZ4 (e₁ e₂ : LinkZ4) : ℕ :=
  (Finset.univ : Finset (Fin 4)).sup fun ρ => (e₁.2 ρ - e₂.2 ρ).natAbs

def linkTimeDistZ4 (e₁ e₂ : LinkZ4) : ℕ := (e₁.2 3 - e₂.2 3).natAbs

lemma linkTimeDistZ4_le_linkDistZ4 (e₁ e₂ : LinkZ4) : linkTimeDistZ4 e₁ e₂ ≤ linkDistZ4 e₁ e₂ :=
  Finset.le_sup (f := fun ρ : Fin 4 => (e₁.2 ρ - e₂.2 ρ).natAbs) (Finset.mem_univ (3 : Fin 4))

/-- Minimum 4D `ℓ∞` distance and Euclidean time separation between two finite link sets. -/
def linkSetDistZ4 (E₁ E₂ : Finset LinkZ4) : ℕ :=
  if h : E₁.Nonempty ∧ E₂.Nonempty then
    (E₁ ×ˢ E₂).inf' (h.1.product h.2) (fun x => linkDistZ4 x.1 x.2)
  else 0

def linkSetTimeDistZ4 (E₁ E₂ : Finset LinkZ4) : ℕ :=
  if h : E₁.Nonempty ∧ E₂.Nonempty then
    (E₁ ×ˢ E₂).inf' (h.1.product h.2) (fun x => linkTimeDistZ4 x.1 x.2)
  else 0

theorem linkSetTimeDistZ4_le_linkSetDistZ4 (E₁ E₂ : Finset LinkZ4) :
    linkSetTimeDistZ4 E₁ E₂ ≤ linkSetDistZ4 E₁ E₂ := by
  unfold linkSetTimeDistZ4 linkSetDistZ4; split_ifs with h
  · rw [Finset.le_inf'_iff]; intro x hx
    exact (Finset.inf'_le (fun y : LinkZ4 × LinkZ4 => linkTimeDistZ4 y.1 y.2) hx).trans
      (linkTimeDistZ4_le_linkDistZ4 x.1 x.2)
  · exact le_rfl

/-- Canonical covering plaquette for an ambient link `e = (μ, v)`, sharing base site `v`,
containing `e` as an edge, and equivariant under translations and site-plane time reflection. -/
def coverPlaqOfLink (e : LinkZ4) : PlaqZ4 :=
  match e.1 with
  | ⟨0, _⟩ => (⟨(0, 1), by decide⟩, e.2)
  | ⟨1, _⟩ => (⟨(0, 1), by decide⟩, e.2)
  | ⟨2, _⟩ => (⟨(0, 2), by decide⟩, e.2)
  | ⟨3, _⟩ => (⟨(0, 3), by decide⟩, e.2)

@[simp] lemma coverPlaqOfLink_snd (e : LinkZ4) : (coverPlaqOfLink e).2 = e.2 := by
  rcases e with ⟨μ, v⟩; fin_cases μ <;> rfl

lemma mem_plaqEdgesZ4_coverPlaqOfLink (e : LinkZ4) : e ∈ plaqEdgesZ4 (coverPlaqOfLink e) := by
  rcases e with ⟨μ, v⟩; fin_cases μ <;> simp [coverPlaqOfLink, plaqEdgesZ4]

lemma coverPlaqOfLink_shift (w : SiteZ4) (e : LinkZ4) :
    coverPlaqOfLink (shiftLinkZ4 w e) = shiftPlaqZ4 w (coverPlaqOfLink e) := by
  rcases e with ⟨μ, v⟩; fin_cases μ <;> rfl

lemma coverPlaqOfLink_timeReflect (e : LinkZ4) :
    coverPlaqOfLink (timeReflectLink e) = timeReflectPlaq (coverPlaqOfLink e) := by
  rcases e with ⟨μ, v⟩; fin_cases μ <;> simp [coverPlaqOfLink, timeReflectLink, timeReflectPlaq]

/-- Canonical finite plaquette cover of a finite link set `E : Finset LinkZ4`. -/
def coverPlaqsOfLinks (E : Finset LinkZ4) : Finset PlaqZ4 := by
  classical exact E.image coverPlaqOfLink

theorem subset_plaqSetEdgesZ4_coverPlaqsOfLinks (E : Finset LinkZ4) :
    E ⊆ plaqSetEdgesZ4 (coverPlaqsOfLinks E) := fun e he => by
  classical
  exact Finset.mem_biUnion.mpr ⟨coverPlaqOfLink e, Finset.mem_image_of_mem _ he, mem_plaqEdgesZ4_coverPlaqOfLink e⟩

theorem card_coverPlaqsOfLinks_le (E : Finset LinkZ4) : (coverPlaqsOfLinks E).card ≤ E.card := by
  classical exact Finset.card_image_le

lemma plaqSetDistZ4_coverPlaqsOfLinks (E₁ E₂ : Finset LinkZ4) :
    plaqSetDistZ4 (coverPlaqsOfLinks E₁) (coverPlaqsOfLinks E₂) = linkSetDistZ4 E₁ E₂ := by
  classical
  unfold plaqSetDistZ4 linkSetDistZ4 coverPlaqsOfLinks
  have h1 : (E₁.image coverPlaqOfLink).Nonempty ↔ E₁.Nonempty := Finset.image_nonempty
  have h2 : (E₂.image coverPlaqOfLink).Nonempty ↔ E₂.Nonempty := Finset.image_nonempty
  by_cases h : E₁.Nonempty ∧ E₂.Nonempty
  · rw [dif_pos ⟨h1.mpr h.1, h2.mpr h.2⟩, dif_pos h]
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]; rintro ⟨e₁, e₂⟩ hx; rcases Finset.mem_product.mp hx with ⟨he₁, he₂⟩
      have hm : (coverPlaqOfLink e₁, coverPlaqOfLink e₂) ∈ E₁.image coverPlaqOfLink ×ˢ E₂.image coverPlaqOfLink :=
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ he₁, Finset.mem_image_of_mem _ he₂⟩
      exact (Finset.inf'_le (fun y : PlaqZ4 × PlaqZ4 => plaqDistZ4 y.1 y.2) hm).trans_eq
        (by simp [plaqDistZ4, linkDistZ4])
    · rw [Finset.le_inf'_iff]; rintro ⟨p₁, p₂⟩ hy; rcases Finset.mem_product.mp hy with ⟨hp₁, hp₂⟩
      rcases Finset.mem_image.mp hp₁ with ⟨e₁, he₁, rfl⟩; rcases Finset.mem_image.mp hp₂ with ⟨e₂, he₂, rfl⟩
      have hm : (e₁, e₂) ∈ E₁ ×ˢ E₂ := Finset.mem_product.mpr ⟨he₁, he₂⟩
      exact (Finset.inf'_le (fun x : LinkZ4 × LinkZ4 => linkDistZ4 x.1 x.2) hm).trans_eq
        (by simp [plaqDistZ4, linkDistZ4])
  · rw [dif_neg (fun ⟨a, b⟩ => h ⟨h1.mp a, h2.mp b⟩), dif_neg h]

lemma multiPlaqGapPrefactor_mono {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    SUND4Gap.multiPlaqGapPrefactor a₁ a₂ ≤ SUND4Gap.multiPlaqGapPrefactor b₁ b₂ := by
  unfold SUND4Gap.multiPlaqGapPrefactor
  have h1R : (a₁ : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast h₁
  have h12R : ((a₁ + a₂ : ℕ) : ℝ) ≤ ((b₁ + b₂ : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add h₁ h₂
  exact mul_le_mul
    (mul_le_mul (by linarith) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity))
    (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by positivity)

/-! ### 2. Commutative `ℂ`-`∗`-Algebra of Finite-Link-Support Continuous Observables `LocalLinkObs N` -/

/-- Predicate that `f : (LinkZ4 → CompactSU N) → ℂ` is continuous and depends only on finitely many links. -/
def IsLocalLinkFun (N : ℕ) (f : (LinkZ4 → CompactSU N) → ℂ) : Prop :=
  ∃ E : Finset LinkZ4,
    (∀ U V : LinkZ4 → CompactSU N, (∀ e ∈ E, U e = V e) → f U = f V) ∧
    Continuous (fun u : { e : LinkZ4 // e ∈ E } → CompactSU N => f (extendByOneSUN u))

private lemma isLocalLinkFun_cont_ext {N : ℕ} {f : (LinkZ4 → CompactSU N) → ℂ}
    (hf : IsLocalLinkFun N f) (E : Finset LinkZ4) :
    Continuous (fun u : { e : LinkZ4 // e ∈ E } → CompactSU N => f (extendByOneSUN u)) := by
  classical
  rcases hf with ⟨E₀, hDep, hCont⟩
  let proj : ({ e : LinkZ4 // e ∈ E } → CompactSU N) → ({ e : LinkZ4 // e ∈ E₀ } → CompactSU N) :=
    fun u e => if h : e.1 ∈ E then u ⟨e.1, h⟩ else 1
  have hProj : Continuous proj := continuous_pi fun e => by dsimp only [proj]; split_ifs; exact continuous_apply _; exact continuous_const
  have hEq : (fun u : { e : LinkZ4 // e ∈ E } → CompactSU N => f (extendByOneSUN u)) =
      fun u => f (extendByOneSUN (proj u)) := funext fun u => hDep _ _ fun e he => by
    simp only [extendByOneSUN, proj]; rw [dif_pos he]
  rw [hEq]; exact hCont.comp hProj

private lemma isLocalLinkFun_bin {N : ℕ} {f g : (LinkZ4 → CompactSU N) → ℂ}
    (hf : IsLocalLinkFun N f) (hg : IsLocalLinkFun N g) (op : ℂ → ℂ → ℂ)
    (hOp : Continuous (fun p : ℂ × ℂ => op p.1 p.2)) :
    IsLocalLinkFun N (fun U => op (f U) (g U)) := by
  classical
  rcases hf with ⟨E₁, hD1, hC1⟩; rcases hg with ⟨E₂, hD2, hC2⟩
  refine ⟨E₁ ∪ E₂, fun U V hUV => ?_,
    hOp.comp ((isLocalLinkFun_cont_ext ⟨E₁, hD1, hC1⟩ _).prodMk (isLocalLinkFun_cont_ext ⟨E₂, hD2, hC2⟩ _))⟩
  dsimp only
  rw [hD1 U V fun e he => hUV e (Finset.mem_union_left _ he),
    hD2 U V fun e he => hUV e (Finset.mem_union_right _ he)]

/-- Commutative unital `ℂ`-`∗`-subalgebra of all finite-link-support continuous observables on `ℤ⁴`. -/
def localLinkSubalgebra (N : ℕ) : StarSubalgebra ℂ ((LinkZ4 → CompactSU N) → ℂ) where
  carrier := { f | IsLocalLinkFun N f }
  mul_mem' hf hg := isLocalLinkFun_bin hf hg (· * ·) continuous_mul
  one_mem' := ⟨∅, fun _ _ _ => rfl, continuous_const⟩
  add_mem' hf hg := isLocalLinkFun_bin hf hg (· + ·) continuous_add
  zero_mem' := ⟨∅, fun _ _ _ => rfl, continuous_const⟩
  algebraMap_mem' _ := ⟨∅, fun _ _ _ => rfl, continuous_const⟩
  star_mem' := fun {_} ⟨E, hD, hC⟩ =>
    ⟨E, fun U V hUV => congrArg (starRingEnd ℂ) (hD U V hUV), Complex.continuous_conj.comp hC⟩

/-- Type of general finite-link-support continuous local observables on `ℤ⁴` `SU(N)` gauge fields,
carrying native Mathlib `CommRing`, `Algebra ℂ`, `StarRing`, and `StarModule ℂ` instances. -/
abbrev LocalLinkObs (N : ℕ) : Type := localLinkSubalgebra N

namespace LocalLinkObs

/-- Underlying function `(LinkZ4 → CompactSU N) → ℂ` of a local observable. -/
abbrev eval {N : ℕ} (F : LocalLinkObs N) : (LinkZ4 → CompactSU N) → ℂ := F.1

/-- Predicate asserting that `F` depends only on the link variables in `E`. -/
def SupportedOn {N : ℕ} (F : LocalLinkObs N) (E : Finset LinkZ4) : Prop :=
  ∀ U V : LinkZ4 → CompactSU N, (∀ e ∈ E, U e = V e) → F.1 U = F.1 V

/-- Chosen canonical finite link support of `F`. -/
def supp {N : ℕ} (F : LocalLinkObs N) : Finset LinkZ4 := Classical.choose F.2

lemma supportedOn_supp {N : ℕ} (F : LocalLinkObs N) : F.SupportedOn F.supp := (Classical.choose_spec F.2).1

lemma cont_supp {N : ℕ} (F : LocalLinkObs N) :
    Continuous (fun u : { e : LinkZ4 // e ∈ F.supp } → CompactSU N => F.1 (extendByOneSUN u)) :=
  (Classical.choose_spec F.2).2

lemma SupportedOn.mono {N : ℕ} {F : LocalLinkObs N} {E₁ E₂ : Finset LinkZ4}
    (h : F.SupportedOn E₁) (hSub : E₁ ⊆ E₂) : F.SupportedOn E₂ := fun U V hUV => h U V fun e he => hUV e (hSub he)

lemma cont_ext {N : ℕ} (F : LocalLinkObs N) (E : Finset LinkZ4) :
    Continuous (fun u : { e : LinkZ4 // e ∈ E } → CompactSU N => F.1 (extendByOneSUN u)) :=
  isLocalLinkFun_cont_ext F.2 E

lemma cont_box {N : ℕ} (F : LocalLinkObs N) (lo : SiteZ4) (L : Fin 4 → ℕ) :
    Continuous (fun U : Config4D N L => F.1 (extendBoxSUN lo U)) := by
  let proj : Config4D N L → ({ e : LinkZ4 // e ∈ F.supp } → CompactSU N) := fun U e => extendBoxSUN lo U e.1
  have hEq : (fun U : Config4D N L => F.1 (extendBoxSUN lo U)) = fun U => F.1 (extendByOneSUN (proj U)) :=
    funext fun U => F.supportedOn_supp _ _ fun e he => by simp only [extendByOneSUN, proj]; rw [dif_pos he]
  rw [hEq]; exact F.cont_supp.comp (continuous_pi fun e => continuous_extendBoxSUN_apply lo e.1)

/-- Explicit uniform upper bound `≥ 1` on `‖F.1 U‖` (automatic from compactness of `CompactSU N`). -/
def bound {N : ℕ} (F : LocalLinkObs N) : ℝ :=
  max 1 (sSup (Set.range fun u : { e : LinkZ4 // e ∈ F.supp } → CompactSU N => ‖F.1 (extendByOneSUN u)‖))

lemma one_le_bound {N : ℕ} (F : LocalLinkObs N) : 1 ≤ F.bound := le_max_left _ _
lemma bound_pos {N : ℕ} (F : LocalLinkObs N) : 0 < F.bound := lt_of_lt_of_le zero_lt_one F.one_le_bound

theorem norm_le_bound {N : ℕ} (F : LocalLinkObs N) (U : LinkZ4 → CompactSU N) : ‖F.1 U‖ ≤ F.bound := by
  let u : { e : LinkZ4 // e ∈ F.supp } → CompactSU N := fun e => U e.1
  have hEq : F.1 U = F.1 (extendByOneSUN u) :=
    F.supportedOn_supp _ _ fun e he => by simp only [extendByOneSUN, u]; rw [dif_pos he]
  rw [hEq]
  exact (le_csSup (isCompact_range F.cont_supp.norm).bddAbove ⟨u, rfl⟩).trans (le_max_right _ _)

/-- Construct a `LocalLinkObs N` from a function, finite support `E`, dependency, and continuity on `E`. -/
def mkOfSupp {N : ℕ} (E : Finset LinkZ4) (f : (LinkZ4 → CompactSU N) → ℂ)
    (hDep : ∀ U V, (∀ e ∈ E, U e = V e) → f U = f V)
    (hCont : Continuous (fun u : { e : LinkZ4 // e ∈ E } → CompactSU N => f (extendByOneSUN u))) :
    LocalLinkObs N := ⟨f, ⟨E, hDep, hCont⟩⟩

lemma supportedOn_zero {N : ℕ} (E : Finset LinkZ4) : (0 : LocalLinkObs N).SupportedOn E := fun _ _ _ => rfl
lemma supportedOn_one {N : ℕ} (E : Finset LinkZ4) : (1 : LocalLinkObs N).SupportedOn E := fun _ _ _ => rfl
lemma supportedOn_add {N : ℕ} {F G : LocalLinkObs N} {E₁ E₂ : Finset LinkZ4}
    (hF : F.SupportedOn E₁) (hG : G.SupportedOn E₂) : (F + G).SupportedOn (E₁ ∪ E₂) := fun U V hUV =>
  congrArg₂ (· + ·) (hF U V fun e he => hUV e (Finset.mem_union_left _ he))
    (hG U V fun e he => hUV e (Finset.mem_union_right _ he))
lemma supportedOn_sub {N : ℕ} {F G : LocalLinkObs N} {E₁ E₂ : Finset LinkZ4}
    (hF : F.SupportedOn E₁) (hG : G.SupportedOn E₂) : (F - G).SupportedOn (E₁ ∪ E₂) := fun U V hUV =>
  congrArg₂ (· - ·) (hF U V fun e he => hUV e (Finset.mem_union_left _ he))
    (hG U V fun e he => hUV e (Finset.mem_union_right _ he))
lemma supportedOn_mul {N : ℕ} {F G : LocalLinkObs N} {E₁ E₂ : Finset LinkZ4}
    (hF : F.SupportedOn E₁) (hG : G.SupportedOn E₂) : (F * G).SupportedOn (E₁ ∪ E₂) := fun U V hUV =>
  congrArg₂ (· * ·) (hF U V fun e he => hUV e (Finset.mem_union_left _ he))
    (hG U V fun e he => hUV e (Finset.mem_union_right _ he))
lemma supportedOn_smul {N : ℕ} {F : LocalLinkObs N} {E : Finset LinkZ4} (c : ℂ)
    (hF : F.SupportedOn E) : (c • F).SupportedOn E := fun U V hUV => congrArg (c * ·) (hF U V hUV)
lemma supportedOn_star {N : ℕ} {F : LocalLinkObs N} {E : Finset LinkZ4}
    (hF : F.SupportedOn E) : (star F).SupportedOn E := fun U V hUV => congrArg (starRingEnd ℂ) (hF U V hUV)

end LocalLinkObs

/-! ### 3. Ambient `ℤ⁴` Translations & Site-Plane Time Reflection on `LocalLinkObs N` -/

/-- Ambient `ℤ⁴` translation of a local observable `F` by `w : SiteZ4` (shifting support `E ↦ E + w`). -/
def shiftLocalLinkObs {N : ℕ} (w : SiteZ4) (F : LocalLinkObs N) : LocalLinkObs N := by
  classical
  refine LocalLinkObs.mkOfSupp (F.supp.image (shiftLinkZ4 w))
    (fun U => F.1 (fun e => U (shiftLinkZ4 w e)))
    (fun U V hUV => F.supportedOn_supp _ _ fun e he => hUV _ (Finset.mem_image_of_mem _ he)) ?_
  let pull : ({ e : LinkZ4 // e ∈ F.supp.image (shiftLinkZ4 w) } → CompactSU N) →
      ({ e : LinkZ4 // e ∈ F.supp } → CompactSU N) :=
    fun u e => u ⟨shiftLinkZ4 w e.1, Finset.mem_image_of_mem _ e.2⟩
  have hEq : (fun u : { e : LinkZ4 // e ∈ F.supp.image (shiftLinkZ4 w) } → CompactSU N =>
        F.1 (fun e => extendByOneSUN u (shiftLinkZ4 w e))) = fun u => F.1 (extendByOneSUN (pull u)) :=
    funext fun u => F.supportedOn_supp _ _ fun e he => by
      simp only [extendByOneSUN, pull]; rw [dif_pos (Finset.mem_image_of_mem (shiftLinkZ4 w) he), dif_pos he]
  rw [hEq]; exact F.cont_supp.comp (continuous_pi fun _ => continuous_apply _)

@[simp] lemma shiftLocalLinkObs_apply {N : ℕ} (w : SiteZ4) (F : LocalLinkObs N) (U : LinkZ4 → CompactSU N) :
    (shiftLocalLinkObs w F).1 U = F.1 (fun e => U (shiftLinkZ4 w e)) := rfl

lemma shiftLocalLinkObs_supportedOn {N : ℕ} (w : SiteZ4) {F : LocalLinkObs N} {E : Finset LinkZ4}
    (hF : F.SupportedOn E) : (shiftLocalLinkObs w F).SupportedOn (by classical exact E.image (shiftLinkZ4 w)) := by
  classical intro U V hUV; exact hF _ _ fun e he => hUV _ (Finset.mem_image_of_mem _ he)

@[simp] lemma shiftLocalLinkObs_zero_vec {N : ℕ} (F : LocalLinkObs N) : shiftLocalLinkObs 0 F = F := by
  apply Subtype.ext; funext U; simp [shiftLocalLinkObs_apply]

lemma shiftLocalLinkObs_add_vec {N : ℕ} (w₁ w₂ : SiteZ4) (F : LocalLinkObs N) :
    shiftLocalLinkObs w₁ (shiftLocalLinkObs w₂ F) = shiftLocalLinkObs (fun ρ => w₁ ρ + w₂ ρ) F := by
  apply Subtype.ext; funext U; simp only [shiftLocalLinkObs_apply, shiftLinkZ4_add]

@[simp] lemma shiftLocalLinkObs_one {N : ℕ} (w : SiteZ4) : shiftLocalLinkObs w (1 : LocalLinkObs N) = 1 :=
  Subtype.ext rfl
@[simp] lemma shiftLocalLinkObs_add {N : ℕ} (w : SiteZ4) (F G : LocalLinkObs N) :
    shiftLocalLinkObs w (F + G) = shiftLocalLinkObs w F + shiftLocalLinkObs w G := Subtype.ext rfl
@[simp] lemma shiftLocalLinkObs_sub {N : ℕ} (w : SiteZ4) (F G : LocalLinkObs N) :
    shiftLocalLinkObs w (F - G) = shiftLocalLinkObs w F - shiftLocalLinkObs w G := Subtype.ext rfl
@[simp] lemma shiftLocalLinkObs_mul {N : ℕ} (w : SiteZ4) (F G : LocalLinkObs N) :
    shiftLocalLinkObs w (F * G) = shiftLocalLinkObs w F * shiftLocalLinkObs w G := Subtype.ext rfl
@[simp] lemma shiftLocalLinkObs_smul {N : ℕ} (w : SiteZ4) (c : ℂ) (F : LocalLinkObs N) :
    shiftLocalLinkObs w (c • F) = c • shiftLocalLinkObs w F := Subtype.ext rfl
@[simp] lemma shiftLocalLinkObs_star {N : ℕ} (w : SiteZ4) (F : LocalLinkObs N) :
    shiftLocalLinkObs w (star F) = star (shiftLocalLinkObs w F) := Subtype.ext rfl

/-- Ambient site-plane time reflection (`t ↦ -t`) on `ℤ⁴` `SU(N)` link configurations. -/
def timeReflectConfig {N : ℕ} (U : LinkZ4 → CompactSU N) : LinkZ4 → CompactSU N :=
  fun e => if e.1 = 3 then (U (timeReflectLink e))⁻¹ else U (timeReflectLink e)

lemma timeReflectConfig_invol {N : ℕ} (U : LinkZ4 → CompactSU N) :
    timeReflectConfig (timeReflectConfig U) = U := by
  funext e; simp only [timeReflectConfig, timeReflectLink_fst, timeReflectLink_invol]; split_ifs <;> simp

/-- Linear site-plane time reflection on `LocalLinkObs N`: `F ↦ (U ↦ F (timeReflectConfig U))`. -/
def reflectConfigObs {N : ℕ} (F : LocalLinkObs N) : LocalLinkObs N := by
  classical
  refine LocalLinkObs.mkOfSupp (F.supp.image timeReflectLink) (fun U => F.1 (timeReflectConfig U))
    (fun U V hUV => F.supportedOn_supp _ _ fun e he => by
      simp only [timeReflectConfig]; split_ifs
      · exact congrArg Inv.inv (hUV _ (Finset.mem_image_of_mem _ he))
      · exact hUV _ (Finset.mem_image_of_mem _ he)) ?_
  let pull : ({ e : LinkZ4 // e ∈ F.supp.image timeReflectLink } → CompactSU N) →
      ({ e : LinkZ4 // e ∈ F.supp } → CompactSU N) := fun u e =>
    if e.1.1 = 3 then (u ⟨timeReflectLink e.1, Finset.mem_image_of_mem _ e.2⟩)⁻¹
    else u ⟨timeReflectLink e.1, Finset.mem_image_of_mem _ e.2⟩
  have hCont : Continuous pull := continuous_pi fun e => by
    dsimp only [pull]; split_ifs; exact (continuous_apply _).inv; exact continuous_apply _
  have hEq : (fun u : { e : LinkZ4 // e ∈ F.supp.image timeReflectLink } → CompactSU N =>
        F.1 (timeReflectConfig (extendByOneSUN u))) = fun u => F.1 (extendByOneSUN (pull u)) :=
    funext fun u => F.supportedOn_supp _ _ fun e he => by
      simp only [timeReflectConfig, extendByOneSUN, pull]
      rw [dif_pos (Finset.mem_image_of_mem timeReflectLink he), dif_pos he]
  rw [hEq]; exact F.cont_supp.comp hCont

@[simp] lemma reflectConfigObs_apply {N : ℕ} (F : LocalLinkObs N) (U : LinkZ4 → CompactSU N) :
    (reflectConfigObs F).1 U = F.1 (timeReflectConfig U) := rfl

lemma reflectConfigObs_invol {N : ℕ} (F : LocalLinkObs N) : reflectConfigObs (reflectConfigObs F) = F := by
  apply Subtype.ext; funext U; simp [reflectConfigObs_apply, timeReflectConfig_invol]

@[simp] lemma reflectConfigObs_mul {N : ℕ} (F G : LocalLinkObs N) :
    reflectConfigObs (F * G) = reflectConfigObs F * reflectConfigObs G := Subtype.ext rfl

@[simp] lemma reflectConfigObs_star {N : ℕ} (F : LocalLinkObs N) :
    reflectConfigObs (star F) = star (reflectConfigObs F) := Subtype.ext rfl

lemma reflectConfigObs_supportedOn {N : ℕ} {F : LocalLinkObs N} {E : Finset LinkZ4}
    (hF : F.SupportedOn E) : (reflectConfigObs F).SupportedOn (by classical exact E.image timeReflectLink) := by
  classical
  intro U V hUV
  exact hF _ _ fun e he => by
    simp only [timeReflectConfig]; split_ifs
    · exact congrArg Inv.inv (hUV _ (Finset.mem_image_of_mem _ he))
    · exact hUV _ (Finset.mem_image_of_mem _ he)

/-- Antilinear Osterwalder–Schrader reflection `Θ F := star (reflectConfigObs F)` on `LocalLinkObs N`. -/
def osReflectObs {N : ℕ} (F : LocalLinkObs N) : LocalLinkObs N := star (reflectConfigObs F)

@[simp] lemma osReflectObs_apply {N : ℕ} (F : LocalLinkObs N) (U : LinkZ4 → CompactSU N) :
    (osReflectObs F).1 U = starRingEnd ℂ (F.1 (timeReflectConfig U)) := rfl

@[simp] lemma osReflectObs_invol {N : ℕ} (F : LocalLinkObs N) : osReflectObs (osReflectObs F) = F := by
  apply Subtype.ext; funext U; simp [osReflectObs_apply, timeReflectConfig_invol]

@[simp] lemma osReflectObs_one {N : ℕ} : osReflectObs (1 : LocalLinkObs N) = 1 := by
  apply Subtype.ext; funext U; simp [osReflectObs_apply]
@[simp] lemma osReflectObs_add {N : ℕ} (F G : LocalLinkObs N) : osReflectObs (F + G) = osReflectObs F + osReflectObs G := by
  apply Subtype.ext; funext U; simp [osReflectObs_apply]
@[simp] lemma osReflectObs_sub {N : ℕ} (F G : LocalLinkObs N) : osReflectObs (F - G) = osReflectObs F - osReflectObs G := by
  apply Subtype.ext; funext U; simp [osReflectObs_apply]
@[simp] lemma osReflectObs_mul {N : ℕ} (F G : LocalLinkObs N) : osReflectObs (F * G) = osReflectObs F * osReflectObs G := by
  apply Subtype.ext; funext U; simp [osReflectObs_apply]
@[simp] lemma osReflectObs_smul {N : ℕ} (c : ℂ) (F : LocalLinkObs N) :
    osReflectObs (c • F) = starRingEnd ℂ c • osReflectObs F := by
  apply Subtype.ext; funext U; simp [osReflectObs_apply]

lemma osReflectObs_supportedOn {N : ℕ} {F : LocalLinkObs N} {E : Finset LinkZ4}
    (hF : F.SupportedOn E) : (osReflectObs F).SupportedOn (by classical exact E.image timeReflectLink) :=
  LocalLinkObs.supportedOn_star (reflectConfigObs_supportedOn hF)

end
end EverythingIsALie.LatticeGauge.SUND4OSBulk
