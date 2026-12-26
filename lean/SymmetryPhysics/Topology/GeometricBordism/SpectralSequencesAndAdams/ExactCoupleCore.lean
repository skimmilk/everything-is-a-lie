/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Unrolled Bigraded Exact Couples and Derived Pages

Defines bigraded exact couples `(D, E, i, j, k)` over a commutative ring `R` in Adams
`(s, t)`-grading (`s` filtration, `t - s` stem):

- `i : D (s + 1) (t + 1) →ₗ[R] D s t` (preserves stem `t - s`),
- `j : D s t →ₗ[R] E (s + step) (t + step)` (preserves stem `t - s`),
- `k : E s t →ₗ[R] D (s + 1) t` (lowers stem by `1`).

Constructs the derived exact couple `derivedCouple` (`D' = im i`, `E' = ker d / im d`), proves
all three exactness conditions, and defines the iterated pages `page r` (`r ≥ 1`) with
differentials `pageDiff r : E_r s t →ₗ[R] E_r (s + r) (t + r - 1)` satisfying `d_r ∘ d_r = 0`
and `E_{r+1} s t ≃ₗ[R] ker d_r / im d_r`.
-/

noncomputable section

universe u v

namespace SymmetryPhysics.Topology.GeometricBordism.ExactCouple

/-- A bigraded exact couple over a commutative ring `R` at derivation step `step` (page
`r = step + 1`), indexed in Adams `(s, t)`-grading (`s` filtration, `t - s` stem). -/
structure BigradedExactCouple (R : Type u) [CommRing R] (step : ℕ) where
  D : ℤ → ℤ → Type v
  E : ℤ → ℤ → Type v
  [instAddD : ∀ s t, AddCommGroup (D s t)]
  [instModD : ∀ s t, Module R (D s t)]
  [instAddE : ∀ s t, AddCommGroup (E s t)]
  [instModE : ∀ s t, Module R (E s t)]
  i : ∀ s t, D (s + 1) (t + 1) →ₗ[R] D s t
  j : ∀ s t, D s t →ₗ[R] E (s + step) (t + step)
  k : ∀ s t, E s t →ₗ[R] D (s + 1) t
  exact_ij : ∀ s t, LinearMap.range (i s t) = LinearMap.ker (j s t)
  exact_jk : ∀ s t, LinearMap.range (j s t) = LinearMap.ker (k (s + step) (t + step))
  exact_ki : ∀ s t, LinearMap.range (k s (t + 1)) = LinearMap.ker (i s t)

attribute [instance] BigradedExactCouple.instAddD BigradedExactCouple.instModD
  BigradedExactCouple.instAddE BigradedExactCouple.instModE

namespace BigradedExactCouple

section GeneralStep

variable {R : Type u} [CommRing R] {step : ℕ} (C : BigradedExactCouple.{u, v} R step)

/-- Canonical `R`-linear equivalence transporting `D` along equal bidegrees. -/
def dCast {s₁ t₁ s₂ t₂ : ℤ} (hs : s₁ = s₂) (ht : t₁ = t₂) : C.D s₁ t₁ ≃ₗ[R] C.D s₂ t₂ := by
  subst hs; subst ht; exact LinearEquiv.refl R _

/-- Canonical `R`-linear equivalence transporting `E` along equal bidegrees. -/
def eCast {s₁ t₁ s₂ t₂ : ℤ} (hs : s₁ = s₂) (ht : t₁ = t₂) : C.E s₁ t₁ ≃ₗ[R] C.E s₂ t₂ := by
  subst hs; subst ht; exact LinearEquiv.refl R _

@[simp] lemma dCast_self {s t : ℤ} (hs : s = s) (ht : t = t) (x : C.D s t) :
    C.dCast hs ht x = x := rfl

@[simp] lemma eCast_self {s t : ℤ} (hs : s = s) (ht : t = t) (e : C.E s t) :
    C.eCast hs ht e = e := rfl

@[simp] lemma dCast_dCast {s₁ t₁ s₂ t₂ s₃ t₃ : ℤ}
    (hs₁ : s₁ = s₂) (ht₁ : t₁ = t₂) (hs₂ : s₂ = s₃) (ht₂ : t₂ = t₃) (x : C.D s₁ t₁) :
    C.dCast hs₂ ht₂ (C.dCast hs₁ ht₁ x) = C.dCast (hs₁.trans hs₂) (ht₁.trans ht₂) x := by
  subst hs₁; subst ht₁; subst hs₂; subst ht₂; rfl

@[simp] lemma eCast_eCast {s₁ t₁ s₂ t₂ s₃ t₃ : ℤ}
    (hs₁ : s₁ = s₂) (ht₁ : t₁ = t₂) (hs₂ : s₂ = s₃) (ht₂ : t₂ = t₃) (e : C.E s₁ t₁) :
    C.eCast hs₂ ht₂ (C.eCast hs₁ ht₁ e) = C.eCast (hs₁.trans hs₂) (ht₁.trans ht₂) e := by
  subst hs₁; subst ht₁; subst hs₂; subst ht₂; rfl

lemma i_dCast {s₁ t₁ s₂ t₂ : ℤ} (hs : s₁ = s₂) (ht : t₁ = t₂) (x : C.D (s₁ + 1) (t₁ + 1)) :
    C.i s₂ t₂ (C.dCast (by omega) (by omega) x) = C.dCast hs ht (C.i s₁ t₁ x) := by
  subst hs; subst ht; rfl

lemma j_dCast {s₁ t₁ s₂ t₂ : ℤ} (hs : s₁ = s₂) (ht : t₁ = t₂) (x : C.D s₁ t₁) :
    C.j s₂ t₂ (C.dCast hs ht x) = C.eCast (by omega) (by omega) (C.j s₁ t₁ x) := by
  subst hs; subst ht; rfl

lemma k_eCast {s₁ t₁ s₂ t₂ : ℤ} (hs : s₁ = s₂) (ht : t₁ = t₂) (e : C.E s₁ t₁) :
    C.k s₂ t₂ (C.eCast hs ht e) = C.dCast (by omega) ht (C.k s₁ t₁ e) := by
  subst hs; subst ht; rfl

lemma j_comp_i (s t : ℤ) (x : C.D (s + 1) (t + 1)) : C.j s t (C.i s t x) = 0 := by
  change C.i s t x ∈ LinearMap.ker (C.j s t); rw [← C.exact_ij s t]; exact ⟨x, rfl⟩

lemma k_comp_j (s t : ℤ) (x : C.D s t) : C.k (s + step) (t + step) (C.j s t x) = 0 := by
  change C.j s t x ∈ LinearMap.ker (C.k (s + step) (t + step))
  rw [← C.exact_jk s t]; exact ⟨x, rfl⟩

lemma i_comp_k (s t : ℤ) (e : C.E s (t + 1)) : C.i s t (C.k s (t + 1) e) = 0 := by
  change C.k s (t + 1) e ∈ LinearMap.ker (C.i s t); rw [← C.exact_ki s t]; exact ⟨e, rfl⟩

/-! ### Differentials `dOut` and `dIn` -/

/-- Outgoing differential `d = j ∘ k : E s t →ₗ[R] E (s + 1 + step) (t + step)`. -/
def dOut (s t : ℤ) : C.E s t →ₗ[R] C.E (s + 1 + step) (t + step) :=
  (C.j (s + 1) t).comp (C.k s t)

lemma dOut_comp_dOut (s t : ℤ) :
    (C.dOut (s + 1 + step) (t + step)).comp (C.dOut s t) = 0 := by
  ext e
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, dOut]
  rw [C.k_comp_j (s + 1) t (C.k s t e), map_zero]

lemma dOut_dOut (s t : ℤ) (e : C.E s t) :
    C.dOut (s + 1 + step) (t + step) (C.dOut s t e) = 0 :=
  LinearMap.congr_fun (C.dOut_comp_dOut s t) e

lemma dOut_eCast {s₁ t₁ s₂ t₂ : ℤ} (hs : s₁ = s₂) (ht : t₁ = t₂) (e : C.E s₁ t₁) :
    C.dOut s₂ t₂ (C.eCast hs ht e) = C.eCast (by omega) (by omega) (C.dOut s₁ t₁ e) := by
  subst hs; subst ht; rfl

/-- Incoming differential arriving at `E s t`. -/
def dIn (s t : ℤ) : C.E (s - 1 - step) (t - step) →ₗ[R] C.E s t :=
  (C.eCast (by omega) (by omega)).toLinearMap.comp (C.dOut (s - 1 - step) (t - step))

lemma dOut_comp_dIn (s t : ℤ) : (C.dOut s t).comp (C.dIn s t) = 0 := by
  ext e
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, dIn, LinearEquiv.coe_toLinearMap]
  rw [C.dOut_eCast (by omega) (by omega), C.dOut_dOut, map_zero]

lemma range_dIn_le_ker_dOut (s t : ℤ) :
    LinearMap.range (C.dIn s t) ≤ LinearMap.ker (C.dOut s t) := by
  rintro _ ⟨e, rfl⟩; exact LinearMap.congr_fun (C.dOut_comp_dIn s t) e

/-! ### Derived Exact Couple -/

/-- Derived `D`-module `D' s t = im(i : D (s + 1) (t + 1) →ₗ D s t)`. -/
abbrev derivedD (s t : ℤ) : Type v := LinearMap.range (C.i s t)

/-- Cycle submodule `ker (dOut s t)` of `E s t`. -/
abbrev derivedZ (s t : ℤ) : Submodule R (C.E s t) := LinearMap.ker (C.dOut s t)

/-- Boundary submodule `im (dIn s t)` of `E s t`. -/
abbrev derivedB (s t : ℤ) : Submodule R (C.E s t) := LinearMap.range (C.dIn s t)

/-- Derived `E`-module `E' s t = ker d / im d`. -/
abbrev derivedE (s t : ℤ) : Type v :=
  (C.derivedZ s t) ⧸ (Submodule.comap (C.derivedZ s t).subtype (C.derivedB s t))

/-- The map `i' : D' (s + 1) (t + 1) →ₗ[R] D' s t` given by restricting `i`. -/
def derivedI (s t : ℤ) : C.derivedD (s + 1) (t + 1) →ₗ[R] C.derivedD s t where
  toFun y := ⟨C.i s t y.1, ⟨y.1, rfl⟩⟩
  map_add' y₁ y₂ := Subtype.ext (map_add (C.i s t) y₁.1 y₂.1)
  map_smul' r y := Subtype.ext (map_smul (C.i s t) r y.1)

/-- Auxiliary lift of `j` into `derivedZ` before quotienting. -/
def derivedJCycle (s t : ℤ) :
    C.D (s + 1) (t + 1) →ₗ[R] C.derivedZ (s + (step + 1 : ℕ)) (t + (step + 1 : ℕ)) where
  toFun x := ⟨C.eCast (by omega) (by omega) (C.j (s + 1) (t + 1) x), by
    change C.dOut _ _ _ = 0
    rw [C.dOut_eCast (by omega) (by omega), dOut, LinearMap.comp_apply, C.k_comp_j,
      map_zero, map_zero]⟩
  map_add' x₁ x₂ := Subtype.ext (by simp)
  map_smul' r x := Subtype.ext (by simp)

/-- Auxiliary lift of `j` into `derivedE` before descending along `i`. -/
def derivedJPre (s t : ℤ) :
    C.D (s + 1) (t + 1) →ₗ[R] C.derivedE (s + (step + 1 : ℕ)) (t + (step + 1 : ℕ)) :=
  (Submodule.mkQ _).comp (C.derivedJCycle s t)

lemma ker_i_le_ker_derivedJPre (s t : ℤ) :
    LinearMap.ker (C.i s t) ≤ LinearMap.ker (C.derivedJPre s t) := by
  intro x hx
  rw [LinearMap.mem_ker, derivedJPre, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  change C.eCast (by omega) (by omega) (C.j (s + 1) (t + 1) x) ∈ C.derivedB _ _
  rw [← C.exact_ki s t] at hx
  rcases hx with ⟨e, rfl⟩
  refine ⟨C.eCast (by omega) (by omega) e, ?_⟩
  simp only [dIn, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [C.dOut_eCast (by omega) (by omega), eCast_eCast]
  rfl

/-- The map `j' : D' s t →ₗ[R] E' (s + (step + 1)) (t + (step + 1))`. -/
def derivedJ (s t : ℤ) :
    C.derivedD s t →ₗ[R] C.derivedE (s + (step + 1 : ℕ)) (t + (step + 1 : ℕ)) :=
  (Submodule.liftQ (LinearMap.ker (C.i s t)) (C.derivedJPre s t)
    (C.ker_i_le_ker_derivedJPre s t)).comp
      (LinearMap.quotKerEquivRange (C.i s t)).symm.toLinearMap

lemma derivedJ_apply_i (s t : ℤ) (x : C.D (s + 1) (t + 1)) :
    C.derivedJ s t ⟨C.i s t x, ⟨x, rfl⟩⟩ = C.derivedJPre s t x := by
  have h := (LinearMap.quotKerEquivRange (C.i s t)).symm_apply_apply (Submodule.Quotient.mk x)
  change Submodule.liftQ (LinearMap.ker (C.i s t)) (C.derivedJPre s t)
    (C.ker_i_le_ker_derivedJPre s t)
    ((LinearMap.quotKerEquivRange (C.i s t)).symm
      (LinearMap.quotKerEquivRange (C.i s t) (Submodule.Quotient.mk x))) = C.derivedJPre s t x
  rw [h, Submodule.liftQ_apply]

/-- Auxiliary `k` on cycles before descending to `E' = ker d / im d`. -/
def derivedKPre (s t : ℤ) : C.derivedZ s t →ₗ[R] C.derivedD (s + 1) t where
  toFun e := ⟨C.k s t e.1, by rw [C.exact_ij (s + 1) t]; exact e.2⟩
  map_add' e₁ e₂ := Subtype.ext (map_add (C.k s t) e₁.1 e₂.1)
  map_smul' r e := Subtype.ext (map_smul (C.k s t) r e.1)

lemma derivedB_le_ker_derivedKPre (s t : ℤ) :
    Submodule.comap (C.derivedZ s t).subtype (C.derivedB s t) ≤ LinearMap.ker (C.derivedKPre s t) := by
  rintro ⟨e, he⟩ ⟨e', he'⟩
  dsimp at he'
  apply Subtype.ext
  change C.k s t e = 0
  rw [← he']
  simp only [dIn, dOut, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [C.k_eCast (by omega) (by omega), C.k_comp_j, map_zero]

/-- The map `k' : E' s t →ₗ[R] D' (s + 1) t`. -/
def derivedK (s t : ℤ) : C.derivedE s t →ₗ[R] C.derivedD (s + 1) t :=
  Submodule.liftQ _ (C.derivedKPre s t) (C.derivedB_le_ker_derivedKPre s t)

lemma derived_exact_ij (s t : ℤ) :
    LinearMap.range (C.derivedI s t) = LinearMap.ker (C.derivedJ s t) := by
  ext ⟨y, x, hxy⟩
  constructor
  · rintro ⟨⟨z, w, hzw⟩, hyz⟩
    have hEq : (⟨y, ⟨x, hxy⟩⟩ : C.derivedD s t) = ⟨C.i s t z, ⟨z, rfl⟩⟩ :=
      Subtype.ext (congrArg Subtype.val hyz.symm)
    rw [LinearMap.mem_ker, hEq, C.derivedJ_apply_i, derivedJPre, LinearMap.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change C.eCast (by omega) (by omega) (C.j (s + 1) (t + 1) z) ∈ C.derivedB _ _
    rw [← hzw, C.j_comp_i, map_zero]
    exact Submodule.zero_mem _
  · intro hker
    have hEq : (⟨y, ⟨x, hxy⟩⟩ : C.derivedD s t) = ⟨C.i s t x, ⟨x, rfl⟩⟩ := Subtype.ext hxy.symm
    rw [LinearMap.mem_ker, hEq, C.derivedJ_apply_i, derivedJPre, LinearMap.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hker
    rcases hker with ⟨e, he⟩
    dsimp [derivedJCycle] at he
    have hje : C.j (s + 1) (t + 1) x =
        C.j (s + 1) (t + 1) (C.k s (t + 1) (C.eCast (by omega) (by omega) e)) := by
      have h1 := congrArg
        (C.eCast (s₁ := s + (step + 1 : ℕ)) (t₁ := t + (step + 1 : ℕ))
          (s₂ := s + 1 + step) (t₂ := t + 1 + step) (by omega) (by omega)) he.symm
      simp only [dIn, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eCast_eCast, eCast_self] at h1
      rw [h1]
      exact (C.dOut_eCast (s₁ := s + (step + 1 : ℕ) - 1 - step)
        (t₁ := t + (step + 1 : ℕ) - step) (s₂ := s) (t₂ := t + 1) (by omega) (by omega) e).symm
    have hsub : x - C.k s (t + 1) (C.eCast (by omega) (by omega) e) ∈
        LinearMap.range (C.i (s + 1) (t + 1)) := by
      rw [C.exact_ij (s + 1) (t + 1), LinearMap.mem_ker, map_sub, hje, sub_self]
    refine ⟨⟨x - C.k s (t + 1) (C.eCast (by omega) (by omega) e), hsub⟩, Subtype.ext ?_⟩
    simp [derivedI, map_sub, C.i_comp_k, hxy]

lemma derived_exact_jk (s t : ℤ) :
    LinearMap.range (C.derivedJ s t) =
      LinearMap.ker (C.derivedK (s + (step + 1 : ℕ)) (t + (step + 1 : ℕ))) := by
  ext q
  refine Submodule.Quotient.induction_on _ q fun ⟨e, he⟩ => ?_
  constructor
  · rintro ⟨⟨y, x, hxy⟩, hq⟩
    have hEq : (⟨y, ⟨x, hxy⟩⟩ : C.derivedD s t) = ⟨C.i s t x, ⟨x, rfl⟩⟩ := Subtype.ext hxy.symm
    rw [hEq, C.derivedJ_apply_i] at hq
    rw [LinearMap.mem_ker, ← hq]
    apply Subtype.ext
    change C.k _ _ (C.eCast (by omega) (by omega) (C.j (s + 1) (t + 1) x)) = 0
    rw [C.k_eCast (by omega) (by omega), C.k_comp_j, map_zero]
  · intro hker
    have h0 : C.k (s + (step + 1 : ℕ)) (t + (step + 1 : ℕ)) e = 0 := congrArg Subtype.val hker
    have hk0 : C.k (s + 1 + step) (t + 1 + step)
        (C.eCast (s₁ := s + (step + 1 : ℕ)) (t₁ := t + (step + 1 : ℕ)) (by omega) (by omega) e) =
        0 := by
      rw [C.k_eCast (by omega) (by omega), h0, map_zero]
    have hmem : C.eCast (s₁ := s + (step + 1 : ℕ)) (t₁ := t + (step + 1 : ℕ))
        (by omega) (by omega) e ∈ LinearMap.range (C.j (s + 1) (t + 1)) := by
      rw [C.exact_jk (s + 1) (t + 1)]; exact hk0
    rcases hmem with ⟨x, hx⟩
    refine ⟨⟨C.i s t x, ⟨x, rfl⟩⟩, ?_⟩
    rw [C.derivedJ_apply_i, derivedJPre, LinearMap.comp_apply, Submodule.mkQ_apply]
    congr 1; apply Subtype.ext
    change C.eCast (by omega) (by omega) (C.j (s + 1) (t + 1) x) = e
    rw [hx, eCast_eCast, eCast_self]

lemma derived_exact_ki (s t : ℤ) :
    LinearMap.range (C.derivedK s (t + 1)) = LinearMap.ker (C.derivedI s t) := by
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨q, hq⟩
    refine Submodule.Quotient.induction_on _ q (fun ⟨e, he⟩ hq => ?_) hq
    rw [LinearMap.mem_ker]; apply Subtype.ext
    have hy' : C.k s (t + 1) e = y := congrArg Subtype.val hq
    change C.i s t y = 0; rw [← hy', C.i_comp_k]
  · intro hker
    have hi0 : C.i s t y = 0 := congrArg Subtype.val hker
    have hmem : y ∈ LinearMap.range (C.k s (t + 1)) := by rw [C.exact_ki s t]; exact hi0
    rcases hmem with ⟨e, he⟩
    have hed : C.dOut s (t + 1) e = 0 := by
      rw [dOut, LinearMap.comp_apply, he]; rw [C.exact_ij (s + 1) (t + 1)] at hy; exact hy
    refine ⟨Submodule.Quotient.mk ⟨e, hed⟩, Subtype.ext he⟩

/-- The derived exact couple `(D', E', i', j', k')` at step `step + 1`. -/
def derivedCouple : BigradedExactCouple.{u, v} R (step + 1) where
  D := C.derivedD
  E := C.derivedE
  i := C.derivedI
  j := C.derivedJ
  k := C.derivedK
  exact_ij := C.derived_exact_ij
  exact_jk := C.derived_exact_jk
  exact_ki := C.derived_exact_ki

/-- `m`-fold derived exact couple, advancing the step from `step` to `step + m`. -/
def derivedCoupleIter : (m : ℕ) → BigradedExactCouple.{u, v} R (step + m)
  | 0 => C
  | m + 1 => (derivedCoupleIter m).derivedCouple

end GeneralStep

/-! ### Iterated Pages and Adams Differentials -/

section StepZero

variable {R : Type u} [CommRing R] (C : BigradedExactCouple.{u, v} R 0)

/-- `m`-fold derived exact couple starting at `step = 0` (definitionally at step `m`). -/
def derivedIter : (m : ℕ) → BigradedExactCouple.{u, v} R m
  | 0 => C
  | m + 1 => (derivedIter m).derivedCouple

/-- The `r`-th page exact couple (`r ≥ 1`, with `page 1 = C`). -/
def page (r : ℕ) : BigradedExactCouple.{u, v} R (r - 1) := C.derivedIter (r - 1)

/-- The `E_r`-page module at Adams bidegree `(s, t)`. -/
abbrev pageE (r : ℕ) (s t : ℤ) : Type v := (C.page r).E s t

/-- The `r`-th page differential `d_r : E_r s t →ₗ[R] E_r (s + r) (t + r - 1)` for `r ≥ 1`. -/
def pageDiff (r : ℕ) (hr : 1 ≤ r) (s t : ℤ) :
    C.pageE r s t →ₗ[R] C.pageE r (s + r) (t + r - 1) :=
  ((C.page r).eCast (by omega) (by omega)).toLinearMap.comp ((C.page r).dOut s t)

/-- The incoming `r`-th page differential arriving at `E_r s t` for `r ≥ 1`. -/
def pageDiffIn (r : ℕ) (hr : 1 ≤ r) (s t : ℤ) :
    C.pageE r (s - r) (t - r + 1) →ₗ[R] C.pageE r s t :=
  ((C.page r).dIn s t).comp ((C.page r).eCast (by omega) (by omega)).toLinearMap

lemma pageDiff_comp_pageDiff (r : ℕ) (hr : 1 ≤ r) (s t : ℤ) :
    (C.pageDiff r hr (s + r) (t + r - 1)).comp (C.pageDiff r hr s t) = 0 := by
  ext e
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, pageDiff, LinearEquiv.coe_toLinearMap]
  rw [(C.page r).dOut_eCast (by omega) (by omega), (C.page r).dOut_dOut, map_zero, map_zero]

/-- `E_{r+1} s t` is canonically isomorphic to `ker (pageDiff r) / im (pageDiffIn r)`. -/
def pageE_succ_equiv_cohomology :
    (r : ℕ) → (hr : 1 ≤ r) → (s t : ℤ) →
      C.pageE (r + 1) s t ≃ₗ[R]
        LinearMap.ker (C.pageDiff r hr s t) ⧸
          Submodule.comap (LinearMap.ker (C.pageDiff r hr s t)).subtype
            (LinearMap.range (C.pageDiffIn r hr s t))
  | 0, hr, _, _ => absurd hr (by omega)
  | m + 1, hr, s, t => by
    have hker : (C.page (m + 1)).derivedZ s t = LinearMap.ker (C.pageDiff (m + 1) hr s t) := by
      ext e; simp [derivedZ, pageDiff]
    have hrange : (C.page (m + 1)).derivedB s t = LinearMap.range (C.pageDiffIn (m + 1) hr s t) := by
      ext e
      simp only [derivedB, pageDiffIn, LinearMap.mem_range, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
      exact ⟨fun ⟨x, hx⟩ => ⟨(C.page (m + 1)).eCast (by omega) (by omega) x, by simpa using hx⟩,
        fun ⟨x, hx⟩ => ⟨(C.page (m + 1)).eCast (by omega) (by omega) x, hx⟩⟩
    change (C.page (m + 1)).derivedE s t ≃ₗ[R] _
    refine Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hker) ?_
    ext ⟨e, he⟩
    simp [hrange]

end StepZero

end BigradedExactCouple

end SymmetryPhysics.Topology.GeometricBordism.ExactCouple
