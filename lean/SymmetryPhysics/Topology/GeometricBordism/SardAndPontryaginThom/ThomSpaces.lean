/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.VectorBundle.Constructions
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothRealProj

/-!
# Thom Spaces and the Suspension Isomorphism

Building directly on Mathlib's `Bundle.TotalSpace`, `Bundle.Trivial`, and `VectorBundle.prod`
(`E ×ᵇ Bundle.Trivial B ℝ`), this module constructs:

1. **Disk bundles, sphere bundles, and Thom spaces:** `DiskBundle F E`, `SphereBundle F E`,
   `ThomSpace F E` (quotient of `DiskBundle F E ⊕ PUnit` collapsing `SphereBundle F E ⊔ {∞}`
   to the basepoint `thomBasepoint F E`), functorial `thomMap`, and
   `thomHomeomorphOfTotalHomeo`.
2. **Base cases:** `Th(0 → B) ≃ₜ B ⊕ PUnit` (`thomTrivialZeroHomeomorph`) and
   `Th(ℝ^k → pt) ≃ₜ SmoothSphere k` (`thomTrivialPointHomeomorph`).
3. **Suspension theorem:** `Th(E ×ᵇ Bundle.Trivial B ℝ) ≃ₜ ReducedSuspension (Th E)`
   (`thomDirectSumRealHomeomorph`) for any normed vector bundle over any topological space `B`.
-/

noncomputable section

open Set Metric FiberBundle Topology
open scoped Manifold

namespace SymmetryPhysics.Topology.GeometricBordism.Thom

open SymmetryPhysics.Topology.GeometricBordism.Generators

/-! ### 1. Disk Bundles, Sphere Bundles, and Thom Spaces -/

/-- Closed unit disk bundle `D(E) = {(b, v) ∈ TotalSpace F E | ‖v‖ ≤ 1}`. -/
abbrev DiskBundle {B : Type*} (F : Type*) (E : B → Type*) [∀ b, Norm (E b)] : Type _ :=
  {p : Bundle.TotalSpace F E // ‖p.2‖ ≤ 1}

/-- Unit sphere bundle `S(E) = {(b, v) ∈ TotalSpace F E | ‖v‖ = 1}`. -/
abbrev SphereBundle {B : Type*} (F : Type*) (E : B → Type*) [∀ b, Norm (E b)] : Type _ :=
  {p : Bundle.TotalSpace F E // ‖p.2‖ = 1}

/-- Boundary predicate on `DiskBundle F E ⊕ PUnit` selecting `S(E)` and `∞`. -/
def isThomBoundary {B : Type*} {F : Type*} {E : B → Type*} [∀ b, Norm (E b)] :
    DiskBundle F E ⊕ PUnit.{1} → Prop
  | Sum.inl p => ‖p.1.2‖ = 1
  | Sum.inr _ => True

/-- Equivalence relation on `α` collapsing the subset `{x | P x}` to a single point. -/
private def collapseSetoid {α : Type*} (P : α → Prop) : Setoid α where
  r x y := x = y ∨ (P x ∧ P y)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2, h.1⟩)
      trans := fun h₁ h₂ => by
        rcases h₁ with rfl | ⟨hx, _⟩
        · exact h₂
        · rcases h₂ with rfl | ⟨_, hz⟩
          · exact Or.inr ⟨hx, ‹_›⟩
          · exact Or.inr ⟨hx, hz⟩ }

/-- Equivalence relation collapsing `S(E) ⊔ {∞}` inside `DiskBundle F E ⊕ PUnit`. -/
def thomSetoid {B : Type*} (F : Type*) (E : B → Type*) [∀ b, Norm (E b)] :
    Setoid (DiskBundle F E ⊕ PUnit.{1}) :=
  collapseSetoid (isThomBoundary (F := F) (E := E))

/-- The Thom space `Th(E) = D(E) / S(E)` with canonical basepoint `∞`. -/
def ThomSpace {B : Type*} (F : Type*) (E : B → Type*) [∀ b, Norm (E b)] : Type _ :=
  Quotient (thomSetoid F E)

instance instTopologicalSpaceThomSpace {B : Type*} {F : Type*} {E : B → Type*}
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, Norm (E b)] :
    TopologicalSpace (ThomSpace F E) :=
  inferInstanceAs (TopologicalSpace (Quotient (thomSetoid F E)))

instance instCompactSpaceThomSpace {B : Type*} {F : Type*} {E : B → Type*}
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, Norm (E b)]
    [CompactSpace (DiskBundle F E)] :
    CompactSpace (ThomSpace F E) :=
  inferInstanceAs (CompactSpace (Quotient (thomSetoid F E)))

/-- Canonical basepoint `∞ ∈ Th(E)`. -/
def thomBasepoint {B : Type*} (F : Type*) (E : B → Type*) [∀ b, Norm (E b)] : ThomSpace F E :=
  Quotient.mk (thomSetoid F E) (Sum.inr PUnit.unit)

/-- Quotient projection `D(E) → Th(E)`. -/
def thomMk {B : Type*} {F : Type*} {E : B → Type*} [∀ b, Norm (E b)]
    (p : DiskBundle F E) : ThomSpace F E :=
  Quotient.mk (thomSetoid F E) (Sum.inl p)

lemma continuous_thomMk {B : Type*} {F : Type*} {E : B → Type*}
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, Norm (E b)] :
    Continuous (thomMk (F := F) (E := E)) :=
  continuous_quotient_mk'.comp continuous_inl

lemma thomMk_eq_basepoint_of_norm_eq_one {B : Type*} {F : Type*} {E : B → Type*}
    [∀ b, Norm (E b)] (p : DiskBundle F E) (hp : ‖p.1.2‖ = 1) :
    thomMk p = thomBasepoint F E :=
  Quotient.sound (Or.inr ⟨hp, trivial⟩)

lemma thomMk_eq_basepoint_iff {B : Type*} {F : Type*} {E : B → Type*} [∀ b, Norm (E b)]
    (p : DiskBundle F E) : thomMk p = thomBasepoint F E ↔ ‖p.1.2‖ = 1 := by
  constructor
  · intro h
    rcases Quotient.exact h with h1 | ⟨h2, _⟩
    · exact nomatch h1
    · exact h2
  · exact thomMk_eq_basepoint_of_norm_eq_one p

lemma thomMk_eq_thomMk_iff {B : Type*} {F : Type*} {E : B → Type*} [∀ b, Norm (E b)]
    (p q : DiskBundle F E) :
    thomMk p = thomMk q ↔ p = q ∨ (‖p.1.2‖ = 1 ∧ ‖q.1.2‖ = 1) := by
  constructor
  · intro h
    rcases Quotient.exact h with h1 | h2
    · exact Or.inl (Sum.inl.inj h1)
    · exact Or.inr h2
  · rintro (rfl | h)
    · rfl
    · exact Quotient.sound (Or.inr h)

/-- Descend a map `f : D(E) → Y` constant on `S(E)` with value `y₀` to `Th(E) → Y`. -/
def thomLift {B F Y : Type*} {E : B → Type*} [∀ b, Norm (E b)]
    (y₀ : Y) (f : DiskBundle F E → Y) (hbdry : ∀ p, ‖p.1.2‖ = 1 → f p = y₀) :
    ThomSpace F E → Y :=
  Quotient.lift (Sum.elim f fun _ => y₀) fun x y h => by
    rcases h with rfl | ⟨hx, hy⟩
    · rfl
    · cases x with
      | inr _ => cases y with | inr _ => rfl | inl q => exact (hbdry q hy).symm
      | inl p => cases y with
        | inr _ => exact hbdry p hx
        | inl q => dsimp only [Sum.elim_inl]; rw [hbdry p hx, hbdry q hy]

lemma continuous_thomLift {B F Y : Type*} {E : B → Type*}
    [TopologicalSpace (Bundle.TotalSpace F E)] [TopologicalSpace Y] [∀ b, Norm (E b)]
    {y₀ : Y} {f : DiskBundle F E → Y} (hf : Continuous f)
    (hbdry : ∀ p, ‖p.1.2‖ = 1 → f p = y₀) :
    Continuous (thomLift y₀ f hbdry) :=
  (hf.sumElim continuous_const).quotient_lift _

/-- Functorial map `Th(E₁) → Th(E₂)` induced by a norm-preserving map of bundle total spaces. -/
def thomMap {B₁ B₂ F₁ F₂ : Type*} {E₁ : B₁ → Type*} {E₂ : B₂ → Type*}
    [∀ b, Norm (E₁ b)] [∀ b, Norm (E₂ b)]
    (φ : Bundle.TotalSpace F₁ E₁ → Bundle.TotalSpace F₂ E₂)
    (hnorm : ∀ p, ‖(φ p).2‖ = ‖p.2‖) :
    ThomSpace F₁ E₁ → ThomSpace F₂ E₂ :=
  thomLift (thomBasepoint F₂ E₂) (fun p => thomMk ⟨φ p.1, by rw [hnorm]; exact p.2⟩)
    fun p hp => thomMk_eq_basepoint_of_norm_eq_one _ (by rw [hnorm]; exact hp)

lemma continuous_thomMap {B₁ B₂ F₁ F₂ : Type*} {E₁ : B₁ → Type*} {E₂ : B₂ → Type*}
    [TopologicalSpace (Bundle.TotalSpace F₁ E₁)] [TopologicalSpace (Bundle.TotalSpace F₂ E₂)]
    [∀ b, Norm (E₁ b)] [∀ b, Norm (E₂ b)]
    (φ : Bundle.TotalSpace F₁ E₁ → Bundle.TotalSpace F₂ E₂)
    (hφ : Continuous φ) (hnorm : ∀ p, ‖(φ p).2‖ = ‖p.2‖) :
    Continuous (thomMap φ hnorm) :=
  continuous_thomLift (continuous_thomMk.comp ((hφ.comp continuous_subtype_val).subtype_mk _)) _

@[simp] lemma thomMap_basepoint {B₁ B₂ F₁ F₂ : Type*} {E₁ : B₁ → Type*} {E₂ : B₂ → Type*}
    [∀ b, Norm (E₁ b)] [∀ b, Norm (E₂ b)]
    (φ : Bundle.TotalSpace F₁ E₁ → Bundle.TotalSpace F₂ E₂)
    (hnorm : ∀ p, ‖(φ p).2‖ = ‖p.2‖) :
    thomMap φ hnorm (thomBasepoint F₁ E₁) = thomBasepoint F₂ E₂ := rfl

lemma thomMap_id {B F : Type*} {E : B → Type*} [∀ b, Norm (E b)] :
    thomMap (id : Bundle.TotalSpace F E → Bundle.TotalSpace F E) (fun _ => rfl) = id := by
  funext x
  induction x using Quotient.inductionOn with
  | h o => cases o <;> rfl

lemma thomMap_comp {B₁ B₂ B₃ F₁ F₂ F₃ : Type*}
    {E₁ : B₁ → Type*} {E₂ : B₂ → Type*} {E₃ : B₃ → Type*}
    [∀ b, Norm (E₁ b)] [∀ b, Norm (E₂ b)] [∀ b, Norm (E₃ b)]
    (ψ : Bundle.TotalSpace F₂ E₂ → Bundle.TotalSpace F₃ E₃) (hψ : ∀ p, ‖(ψ p).2‖ = ‖p.2‖)
    (φ : Bundle.TotalSpace F₁ E₁ → Bundle.TotalSpace F₂ E₂) (hφ : ∀ p, ‖(φ p).2‖ = ‖p.2‖) :
    thomMap (ψ ∘ φ) (fun p => (hψ (φ p)).trans (hφ p)) = thomMap ψ hψ ∘ thomMap φ hφ := by
  funext x
  induction x using Quotient.inductionOn with
  | h o => cases o <;> rfl

/-- A norm-preserving homeomorphism of bundle total spaces induces a homeomorphism of Thom spaces. -/
def thomHomeomorphOfTotalHomeo {B₁ B₂ F₁ F₂ : Type*} {E₁ : B₁ → Type*} {E₂ : B₂ → Type*}
    [TopologicalSpace (Bundle.TotalSpace F₁ E₁)] [TopologicalSpace (Bundle.TotalSpace F₂ E₂)]
    [∀ b, Norm (E₁ b)] [∀ b, Norm (E₂ b)]
    (e : Bundle.TotalSpace F₁ E₁ ≃ₜ Bundle.TotalSpace F₂ E₂)
    (hnorm : ∀ p, ‖(e p).2‖ = ‖p.2‖) :
    ThomSpace F₁ E₁ ≃ₜ ThomSpace F₂ E₂ where
  toFun := thomMap e hnorm
  invFun := thomMap e.symm (fun q => by rw [← hnorm (e.symm q), e.apply_symm_apply])
  left_inv x := by
    induction x using Quotient.inductionOn with
    | h o => cases o with
      | inr _ => rfl
      | inl p => exact congrArg thomMk (Subtype.ext (e.symm_apply_apply p.1))
  right_inv y := by
    induction y using Quotient.inductionOn with
    | h o => cases o with
      | inr _ => rfl
      | inl q => exact congrArg thomMk (Subtype.ext (e.apply_symm_apply q.1))
  continuous_toFun := continuous_thomMap e e.continuous hnorm
  continuous_invFun := continuous_thomMap e.symm e.symm.continuous _

/-! ### 2. Base Cases: `Th(0 → B) ≃ₜ B ⊕ PUnit` and `Th(ℝ^k → pt) ≃ₜ SmoothSphere k` -/

/-- The Thom space of the rank-`0` trivial bundle over `B` is `B_+ = B ⊕ PUnit`. -/
def thomTrivialZeroHomeomorph (B : Type*) [TopologicalSpace B] :
    ThomSpace (EuclideanSpace ℝ (Fin 0)) (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0))) ≃ₜ
      B ⊕ PUnit.{1} where
  toFun := Quotient.lift (Sum.elim (fun p => Sum.inl p.1.1) (fun _ => Sum.inr PUnit.unit))
    fun x y h => by
      rcases h with rfl | ⟨hx, hy⟩
      · rfl
      · cases x with
        | inr _ => cases y with
          | inr _ => rfl
          | inl q =>
            have h0 : ‖q.1.2‖ = 0 := by simp [Subsingleton.elim q.1.2 0]
            exact absurd (h0.symm.trans hy) zero_ne_one
        | inl p =>
          have h0 : ‖p.1.2‖ = 0 := by simp [Subsingleton.elim p.1.2 0]
          exact absurd (h0.symm.trans hx) zero_ne_one
  invFun := Sum.elim
    (fun b => thomMk ⟨Bundle.TotalSpace.mk b (0 : EuclideanSpace ℝ (Fin 0)), by simp⟩)
    (fun _ => thomBasepoint _ _)
  left_inv x := by
    induction x using Quotient.inductionOn with
    | h o => cases o with
      | inr _ => rfl
      | inl p =>
        rcases p with ⟨⟨b, v⟩, hv⟩
        exact congrArg thomMk (Subtype.ext
          (Bundle.TotalSpace.ext rfl (heq_of_eq (Subsingleton.elim 0 v))))
  right_inv o := by cases o <;> rfl
  continuous_toFun :=
    ((continuous_inl.comp ((FiberBundle.continuous_proj _ _).comp continuous_subtype_val)).sumElim
      continuous_const).quotient_lift _
  continuous_invFun :=
    (continuous_thomMk.comp
      (((Bundle.Trivial.homeomorphProd B (EuclideanSpace ℝ (Fin 0))).symm.continuous.comp
        (continuous_id.prodMk continuous_const)).subtype_mk _)).sumElim continuous_const

/-- Prepend scalar `a` to `w ∈ ℝ^k` to obtain a vector in `ℝ^{k+1}`. -/
def sphereCons {k : ℕ} (a : ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm (Fin.cons a fun i => w i)

lemma norm_sq_sphereCons {k : ℕ} (a : ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    ‖sphereCons a w‖ ^ 2 = a ^ 2 + ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp [sphereCons]

lemma continuous_sphereCons {k : ℕ} :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin k) => sphereCons p.1 p.2) :=
  (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm.continuous.comp
    (continuous_pi fun i => Fin.cases continuous_fst
      (fun j => (EuclideanSpace.proj j).continuous.comp continuous_snd) i)

/-- The Thom space of the trivial rank-`k` bundle over a point is homeomorphic to `S^k`. -/
def thomTrivialPointHomeomorph (k : ℕ) :
    ThomSpace (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin k))) ≃ₜ
      SmoothSphere k := by
  let np : SmoothSphere k := ⟨EuclideanSpace.single 0 1, by simp⟩
  let toSph : DiskBundle (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin k))) → SmoothSphere k := fun p =>
    let v : EuclideanSpace ℝ (Fin k) := p.1.2
    ⟨sphereCons (2 * ‖v‖ ^ 2 - 1) ((2 * Real.sqrt (1 - ‖v‖ ^ 2)) • v), by
      have hle : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v, p.2]
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖sphereCons (2 * ‖v‖ ^ 2 - 1) ((2 * Real.sqrt (1 - ‖v‖ ^ 2)) • v)‖ ^ 2 = 1 := by
        rw [norm_sq_sphereCons, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _)), mul_pow, mul_pow,
          Real.sq_sqrt (sub_nonneg.mpr hle)]
        ring
      nlinarith [norm_nonneg (sphereCons (2 * ‖v‖ ^ 2 - 1) ((2 * Real.sqrt (1 - ‖v‖ ^ 2)) • v))]⟩
  have htoSph_bdry : ∀ p, ‖p.1.2‖ = 1 → toSph p = np := fun p hp => by
    apply Subtype.ext; apply PiLp.ext; intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change 2 * ‖p.1.2‖ ^ 2 - 1 = (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) 0
      rw [hp]; simp; norm_num
    · change (2 * Real.sqrt (1 - ‖p.1.2‖ ^ 2)) * p.1.2 j =
        (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) j.succ
      rw [hp]; simp
  let f : ThomSpace (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin k))) → SmoothSphere k :=
    thomLift np toSph htoSph_bdry
  have hf_cont : Continuous f := by
    refine continuous_thomLift ?_ htoSph_bdry
    have hv : Continuous (fun p : DiskBundle (EuclideanSpace ℝ (Fin k))
        (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin k))) => (p.1.2 : EuclideanSpace ℝ (Fin k))) :=
      continuous_snd.comp ((Bundle.Trivial.homeomorphProd PUnit.{1} _).continuous.comp
        continuous_subtype_val)
    exact (continuous_sphereCons.comp
      (((continuous_const.mul (hv.norm.pow 2)).sub continuous_const).prodMk
        ((continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.sub (hv.norm.pow 2)))).smul hv))).subtype_mk _
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hnp_iff : ∀ p : DiskBundle (EuclideanSpace ℝ (Fin k))
        (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin k))), toSph p = np ↔ ‖p.1.2‖ = 1 := fun p => by
      refine ⟨fun h => ?_, htoSph_bdry p⟩
      have h0 := congrArg (fun z : SmoothSphere k => z.1 0) h
      change 2 * ‖p.1.2‖ ^ 2 - 1 = 1 at h0
      nlinarith [norm_nonneg p.1.2]
    induction a using Quotient.inductionOn with
    | h oa =>
      induction b using Quotient.inductionOn with
      | h ob =>
        cases oa with
        | inr _ => cases ob with
          | inr _ => rfl
          | inl q => exact (thomMk_eq_basepoint_of_norm_eq_one q ((hnp_iff q).mp hab.symm)).symm
        | inl p => cases ob with
          | inr _ => exact thomMk_eq_basepoint_of_norm_eq_one p ((hnp_iff p).mp hab)
          | inl q =>
            by_cases hp : ‖p.1.2‖ = 1
            · have hq : ‖q.1.2‖ = 1 := (hnp_iff q).mp (hab.symm.trans (htoSph_bdry p hp))
              exact (thomMk_eq_thomMk_iff p q).mpr (Or.inr ⟨hp, hq⟩)
            · have h0 := congrArg (fun z : SmoothSphere k => z.1 0) hab
              change 2 * ‖p.1.2‖ ^ 2 - 1 = 2 * ‖q.1.2‖ ^ 2 - 1 at h0
              have hnorm_eq : ‖p.1.2‖ ^ 2 = ‖q.1.2‖ ^ 2 := by linarith
              have hlt : ‖p.1.2‖ ^ 2 < 1 := lt_of_le_of_ne (by nlinarith [norm_nonneg p.1.2, p.2])
                (fun h => hp (by nlinarith [norm_nonneg p.1.2]))
              have hsqrt_ne : 2 * Real.sqrt (1 - ‖p.1.2‖ ^ 2) ≠ 0 := by
                have : 0 < Real.sqrt (1 - ‖p.1.2‖ ^ 2) := Real.sqrt_pos.mpr (by linarith)
                linarith
              have hv_eq : p.1.2 = q.1.2 := by
                apply PiLp.ext; intro j
                have hj := congrArg (fun z : SmoothSphere k => z.1 j.succ) hab
                change (2 * Real.sqrt (1 - ‖p.1.2‖ ^ 2)) * p.1.2 j =
                  (2 * Real.sqrt (1 - ‖q.1.2‖ ^ 2)) * q.1.2 j at hj
                rw [← hnorm_eq] at hj
                exact mul_left_cancel₀ hsqrt_ne hj
              exact congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext (Subsingleton.elim _ _)
                (heq_of_eq hv_eq)))
  have hf_surj : Function.Surjective f := by
    intro z
    by_cases hz : z = np
    · exact ⟨thomBasepoint _ _, hz.symm⟩
    · have hnorm : ‖z.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp z.2
      let w : EuclideanSpace ℝ (Fin k) := (EuclideanSpace.equiv (Fin k) ℝ).symm fun j => z.1 j.succ
      have hsplit : (z.1 0) ^ 2 + ‖w‖ ^ 2 = 1 := by
        have := norm_sq_sphereCons (z.1 0) w
        have heta : sphereCons (z.1 0) w = z.1 := by
          apply PiLp.ext; intro i; refine Fin.cases rfl (fun _ => rfl) i
        rw [heta, hnorm] at this; linarith
      have hz0_lt : z.1 0 < 1 := by
        have hle : z.1 0 ≤ 1 := by nlinarith [sq_nonneg ‖w‖]
        refine lt_of_le_of_ne hle fun h1 => hz ?_
        apply Subtype.ext; apply PiLp.ext; intro i
        refine Fin.cases (by simp [np, h1]) (fun j => ?_) i
        have hw0 : ‖w‖ ^ 2 = 0 := by rw [h1] at hsplit; linarith
        have hwz : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw0)
        simpa [np, w] using congrArg (fun u : EuclideanSpace ℝ (Fin k) => u j) hwz
      have hden_pos : 0 < Real.sqrt (2 * (1 - z.1 0)) := Real.sqrt_pos.mpr (by linarith)
      let v : EuclideanSpace ℝ (Fin k) := (Real.sqrt (2 * (1 - z.1 0)))⁻¹ • w
      have hv_sq : ‖v‖ ^ 2 = (1 + z.1 0) / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden_pos), mul_pow, inv_pow,
          Real.sq_sqrt (by linarith)]
        have hw_sq : ‖w‖ ^ 2 = (1 - z.1 0) * (1 + z.1 0) := by linarith
        rw [hw_sq]; field_simp [show (1 - z.1 0) ≠ 0 by linarith]
      have hv_le : ‖v‖ ≤ 1 := by nlinarith [norm_nonneg v]
      refine ⟨thomMk ⟨Bundle.TotalSpace.mk PUnit.unit v, hv_le⟩, ?_⟩
      apply Subtype.ext; apply PiLp.ext; intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change 2 * ‖v‖ ^ 2 - 1 = z.1 0; rw [hv_sq]; ring
      · change (2 * Real.sqrt (1 - ‖v‖ ^ 2)) * ((Real.sqrt (2 * (1 - z.1 0)))⁻¹ * w j) = z.1 j.succ
        have h1v : 1 - ‖v‖ ^ 2 = (1 - z.1 0) / 2 := by rw [hv_sq]; ring
        rw [h1v]
        have hprod : 2 * Real.sqrt ((1 - z.1 0) / 2) = Real.sqrt (2 * (1 - z.1 0)) := by
          have hsq' : (2 * Real.sqrt ((1 - z.1 0) / 2)) ^ 2 = 2 * (1 - z.1 0) := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
          rw [← hsq', Real.sqrt_sq (by positivity)]
        rw [← mul_assoc, hprod, mul_inv_cancel₀ hden_pos.ne', one_mul]; rfl
  haveI : CompactSpace (DiskBundle (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin k)))) := by
    let eD : DiskBundle (EuclideanSpace ℝ (Fin k))
        (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin k))) ≃ₜ
        ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
      { toFun := fun p => ⟨p.1.2, by simpa [Metric.mem_closedBall, dist_zero_right] using p.2⟩
        invFun := fun v => ⟨Bundle.TotalSpace.mk PUnit.unit v.1, by
          have hv := Metric.mem_closedBall.mp v.2
          rwa [dist_zero_right] at hv⟩
        left_inv := fun ⟨⟨⟨⟩, _⟩, _⟩ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact continuous_snd.comp ((Bundle.Trivial.homeomorphProd PUnit.{1} _).continuous.comp
            continuous_subtype_val)
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          exact (Bundle.Trivial.homeomorphProd PUnit.{1} _).symm.continuous.comp
            (continuous_const.prodMk continuous_subtype_val) }
    have : CompactSpace ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact eD.symm.compactSpace
  exact hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)

/-! ### 3. Reduced Suspension and `Th(E ×ᵇ Bundle.Trivial B ℝ) ≃ₜ ReducedSuspension (Th E)` -/

/-- Boundary predicate for reduced suspension: `{x₀} × I ∪ X × {0, 1}`. -/
def isSuspBoundary {X : Type*} (x₀ : X) (p : X × unitInterval) : Prop :=
  p.1 = x₀ ∨ p.2 = 0 ∨ p.2 = 1

/-- Equivalence relation defining the reduced suspension `ΣX` of a pointed space `(X, x₀)`. -/
def suspSetoid (X : Type*) (x₀ : X) : Setoid (X × unitInterval) :=
  collapseSetoid (isSuspBoundary x₀)

/-- Reduced suspension `Σ(X, x₀) = (X × I) / (X × {0, 1} ∪ {x₀} × I)`. -/
def ReducedSuspension (X : Type*) (x₀ : X) : Type _ := Quotient (suspSetoid X x₀)

instance instTopologicalSpaceReducedSuspension (X : Type*) [TopologicalSpace X] (x₀ : X) :
    TopologicalSpace (ReducedSuspension X x₀) :=
  inferInstanceAs (TopologicalSpace (Quotient (suspSetoid X x₀)))

/-- Quotient projection `X × I → Σ(X, x₀)`. -/
def suspMk {X : Type*} (x₀ : X) (x : X) (s : unitInterval) : ReducedSuspension X x₀ :=
  Quotient.mk (suspSetoid X x₀) (x, s)

/-- Basepoint of `Σ(X, x₀)`. -/
def suspBasepoint {X : Type*} (x₀ : X) : ReducedSuspension X x₀ := suspMk x₀ x₀ 0

lemma suspMk_eq_basepoint {X : Type*} {x₀ : X} {x : X} {s : unitInterval}
    (h : isSuspBoundary x₀ (x, s)) : suspMk x₀ x s = suspBasepoint x₀ :=
  Quotient.sound (Or.inr ⟨h, Or.inl rfl⟩)

/-- For any normed vector bundle `E` over any base `B`, `Th(E ×ᵇ ℝ) ≃ₜ Σ(Th E)`. -/
def thomDirectSumRealHomeomorph {B : Type*} [TopologicalSpace B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] :
    ThomSpace (F × ℝ) (fun b => E b × Bundle.Trivial B ℝ b) ≃ₜ
      ReducedSuspension (ThomSpace F E) (thomBasepoint F E) := by
  let x₀ := thomBasepoint F E
  let toSuspDisk : DiskBundle (F × ℝ) (fun b => E b × Bundle.Trivial B ℝ b) →
      ReducedSuspension (ThomSpace F E) x₀ := fun p =>
    have hle : max ‖p.1.2.1‖ |p.1.2.2| ≤ 1 := by simpa [Prod.norm_def, Real.norm_eq_abs] using p.2
    have hv : ‖p.1.2.1‖ ≤ 1 := (le_max_left _ _).trans hle
    have ht : |p.1.2.2| ≤ 1 := (le_max_right _ _).trans hle
    have ht_icc := abs_le.mp ht
    suspMk x₀ (thomMk ⟨Bundle.TotalSpace.mk p.1.1 p.1.2.1, hv⟩)
      ⟨(p.1.2.2 + 1) / 2, by linarith, by linarith⟩
  have htoSusp_bdry : ∀ p, ‖p.1.2‖ = 1 → toSuspDisk p = suspBasepoint x₀ := fun p hp => by
    have hmax : max ‖p.1.2.1‖ |p.1.2.2| = 1 := by simpa [Prod.norm_def, Real.norm_eq_abs] using hp
    apply suspMk_eq_basepoint
    rcases eq_or_lt_of_le (le_max_left ‖p.1.2.1‖ |p.1.2.2|) with h1 | hlt
    · left; exact thomMk_eq_basepoint_of_norm_eq_one _ (h1.trans hmax)
    · have h2 : |p.1.2.2| = 1 := by
        rcases max_choice ‖p.1.2.1‖ |p.1.2.2| with hm | hm
        · linarith
        · exact hm.symm.trans hmax
      right
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h2 with hpos | hneg
      · right; apply Subtype.ext; change (p.1.2.2 + 1) / 2 = 1; linarith
      · left; apply Subtype.ext; change (p.1.2.2 + 1) / 2 = 0; linarith
  let fwd : ThomSpace (F × ℝ) (fun b => E b × Bundle.Trivial B ℝ b) →
      ReducedSuspension (ThomSpace F E) x₀ :=
    thomLift (suspBasepoint x₀) toSuspDisk htoSusp_bdry
  have hfwd_cont : Continuous fwd := by
    refine continuous_thomLift ?_ htoSusp_bdry
    have hdiag := (FiberBundle.Prod.isInducing_diag F E ℝ (Bundle.Trivial B ℝ)).continuous
    have hfst : Continuous (fun p : DiskBundle (F × ℝ) (fun b => E b × Bundle.Trivial B ℝ b) =>
        (Bundle.TotalSpace.mk p.1.1 p.1.2.1 : Bundle.TotalSpace F E)) :=
      continuous_fst.comp (hdiag.comp continuous_subtype_val)
    have hsnd : Continuous (fun p : DiskBundle (F × ℝ) (fun b => E b × Bundle.Trivial B ℝ b) =>
        (p.1.2.2 : ℝ)) :=
      continuous_snd.comp ((Bundle.Trivial.homeomorphProd B ℝ).continuous.comp
        (continuous_snd.comp (hdiag.comp continuous_subtype_val)))
    exact continuous_quotient_mk'.comp <|
      (continuous_thomMk.comp (hfst.subtype_mk _)).prodMk
        (((hsnd.add continuous_const).div_const 2).subtype_mk _)
  let bwdRaw : (DiskBundle F E ⊕ PUnit.{1}) × unitInterval →
      ThomSpace (F × ℝ) (fun b => E b × Bundle.Trivial B ℝ b) := fun ⟨o, s⟩ =>
    match o with
    | Sum.inr _ => thomBasepoint _ _
    | Sum.inl p =>
      have ht : |2 * (s : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
      thomMk ⟨Bundle.TotalSpace.mk p.1.1 (p.1.2, 2 * (s : ℝ) - 1), by
        simpa [Prod.norm_def, Real.norm_eq_abs] using max_le p.2 ht⟩
  have hbwdRaw_cont : Continuous bwdRaw := by
    have hprod : Continuous (fun p : DiskBundle F E × unitInterval =>
        bwdRaw (Sum.inl p.1, p.2)) := by
      refine continuous_thomMk.comp (Continuous.subtype_mk ?_ _)
      rw [(FiberBundle.Prod.isInducing_diag F E ℝ (Bundle.Trivial B ℝ)).continuous_iff]
      refine (continuous_subtype_val.comp continuous_fst).prodMk ?_
      exact (Bundle.Trivial.homeomorphProd B ℝ).symm.continuous.comp <|
        ((FiberBundle.continuous_proj F E).comp (continuous_subtype_val.comp continuous_fst)).prodMk
          ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)
    let e : (DiskBundle F E ⊕ PUnit.{1}) × unitInterval ≃ₜ
        (DiskBundle F E × unitInterval) ⊕ (PUnit.{1} × unitInterval) :=
      Homeomorph.sumProdDistrib
    have hcomp : Continuous (bwdRaw ∘ e.symm) :=
      (hprod.sumElim continuous_const).congr fun x => by cases x <;> rfl
    simpa [Function.comp_def] using hcomp.comp e.continuous
  let bwdProd : ThomSpace F E × unitInterval →
      ThomSpace (F × ℝ) (fun b => E b × Bundle.Trivial B ℝ b) := fun ⟨x, s⟩ =>
    Quotient.liftOn x (fun o => bwdRaw (o, s)) fun o₁ o₂ h => by
      rcases h with rfl | ⟨h₁, h₂⟩
      · rfl
      · have hmk : ∀ o, isThomBoundary o → bwdRaw (o, s) = thomBasepoint _ _ := fun o ho => by
          cases o with
          | inr _ => rfl
          | inl p =>
            apply thomMk_eq_basepoint_of_norm_eq_one
            have hp1 : ‖p.1.2‖ = 1 := ho
            have ht : |2 * (s : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
            simpa [Prod.norm_def, Real.norm_eq_abs, hp1] using max_eq_left ht
        rw [hmk o₁ h₁, hmk o₂ h₂]
  have hbwdProd_cont : Continuous bwdProd :=
    isQuotientMap_quotient_mk'.continuous_lift_prod_left hbwdRaw_cont
  have hbwdProd_bdry : ∀ p : ThomSpace F E × unitInterval,
      isSuspBoundary x₀ p → bwdProd p = thomBasepoint _ _ := fun ⟨x, s⟩ hp => by
    induction x using Quotient.inductionOn with
    | h o =>
      rcases hp with hx | hs | hs
      · cases o with
        | inr _ => rfl
        | inl p =>
          apply thomMk_eq_basepoint_of_norm_eq_one
          have hp1 : ‖p.1.2‖ = 1 := (thomMk_eq_basepoint_iff p).mp hx
          have ht : |2 * (s : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
          simpa [Prod.norm_def, Real.norm_eq_abs, hp1] using max_eq_left ht
      · cases o with
        | inr _ => rfl
        | inl p =>
          apply thomMk_eq_basepoint_of_norm_eq_one
          have hs0 : (s : ℝ) = 0 := congrArg Subtype.val hs
          have ht : |2 * (s : ℝ) - 1| = 1 := by rw [hs0]; norm_num
          simpa [Prod.norm_def, Real.norm_eq_abs, ht] using max_eq_right p.2
      · cases o with
        | inr _ => rfl
        | inl p =>
          apply thomMk_eq_basepoint_of_norm_eq_one
          have hs1 : (s : ℝ) = 1 := congrArg Subtype.val hs
          have ht : |2 * (s : ℝ) - 1| = 1 := by rw [hs1]; norm_num
          simpa [Prod.norm_def, Real.norm_eq_abs, ht] using max_eq_right p.2
  let bwd : ReducedSuspension (ThomSpace F E) x₀ →
      ThomSpace (F × ℝ) (fun b => E b × Bundle.Trivial B ℝ b) :=
    Quotient.lift bwdProd fun p q h => by
      rcases h with rfl | ⟨hp, hq⟩
      · rfl
      · rw [hbwdProd_bdry p hp, hbwdProd_bdry q hq]
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun y => by
        induction y using Quotient.inductionOn with
        | h o => cases o with
          | inr _ => rfl
          | inl p =>
            rcases p with ⟨⟨b, ⟨v, t⟩⟩, hp⟩
            apply congrArg thomMk; apply Subtype.ext; dsimp only
            exact Bundle.TotalSpace.ext rfl
              (heq_of_eq (Prod.ext rfl (by change 2 * ((t + 1) / 2) - 1 = t; ring)))
      right_inv := fun z => by
        induction z using Quotient.inductionOn with
        | h p =>
          rcases p with ⟨x, s⟩
          induction x using Quotient.inductionOn with
          | h o => cases o with
            | inr _ => exact (suspMk_eq_basepoint (Or.inl rfl)).symm
            | inl q =>
              apply congrArg (suspMk x₀ (thomMk q))
              apply Subtype.ext; change ((2 * (s : ℝ) - 1) + 1) / 2 = s; ring
      continuous_toFun := hfwd_cont
      continuous_invFun := hbwdProd_cont.quotient_lift _ }

/-! ### 4. Sanity Checks -/

/-- `Th(0 → Bool)` is homeomorphic to the three-point discrete space `Bool ⊕ PUnit`. -/
example : ThomSpace (EuclideanSpace ℝ (Fin 0))
    (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin 0))) ≃ₜ Bool ⊕ PUnit.{1} :=
  thomTrivialZeroHomeomorph Bool

/-- `Th(ℝ¹ → pt)` is homeomorphic to the circle `S¹`. -/
example : ThomSpace (EuclideanSpace ℝ (Fin 1))
    (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1))) ≃ₜ SmoothSphere 1 :=
  thomTrivialPointHomeomorph 1

end SymmetryPhysics.Topology.GeometricBordism.Thom
