/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.HaagRuelleCovariance4D
import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.BorchersTheorem4D

/-!
# 4D Borchers-Class Asymptotic State Equality & `S`-Matrix Invariance (`S(ψ) = S(φ)`)

Proves the **4D Borchers-Class `S`-Matrix Equality Theorem** on top of the 4D Haag–Ruelle
asymptotic scattering theorem (`HaagRuelleConvergence4D`) and the multi-field direct-sum
formalism (`BorchersAndWLC4D.MultiFieldBackground4D`):

1. **Direct-Sum Bosonic Locality (`strictPureStarOpSpacelikeComm_directSum`):**
   If two bosonic fields `φ, ψ` (`Even ρ₁.parity`, `Even ρ₂.parity`) on a shared
   `WightmanBackground4D H` are self-local and relatively spacelike local (`RelativelyLocal4D φ ψ`),
   and `φ` is vacuum-cyclic, then `directSumStandardField φ hcyc₁ ψ hpar` satisfies
   `StrictPureStarOpSpacelikeComm`.
2. **Borchers-Class Asymptotic State Equality (`borchers_asymptotic_states_eq`):**
   Under isolated mass shell `0 < m < M` and unique vacuum on `bg`, whenever `φ` and `ψ` are
   bosonic, self-local, and relatively spacelike local (`RelativelyLocal4D φ ψ`) AND create the
   **same 1-particle states** from `Ω` (`haagRuelleOneParticle φ = haagRuelleOneParticle ψ` slot
   by slot), their `n`-particle asymptotic `out` and `in` states coincide identically:
   `haagRuelleOut φ = haagRuelleOut ψ` and `haagRuelleIn φ = haagRuelleIn ψ`.
3. **Borchers-Class `S`-Matrix Equality (`borchers_s_matrix_eq`):**
   Exact equality of all scattering matrix elements `haagRuelleSMatrixElem ψ = haagRuelleSMatrixElem φ`
   (defined between the asymptotic ranges `ran Ω_-` and `ran Ω_+`; without the separate assumption
   of asymptotic completeness `ran Ω_+ = ran Ω_- = H`, the `S`-matrix is defined only between these
   two ranges, equivalently as `Ω_+^* Ω_- : ℱ → ℱ`).
4. **Necessity of Matching 1-Particle Labels & Normalization (`scaleFieldOnBg`,
   `borchers_relative_locality_insufficient_without_oneParticle_match`):**
   Relative spacelike locality alone does not make the unnormalized asymptotic states or matrix
   elements agree — the 1-particle labels and normalization must match! We construct the scaled
   field `c • φ` (`c : ℝ`), prove it is self-local and relatively local to `φ` for every `c : ℝ`,
   and prove that whenever `φ` has a nonzero 1-particle state, both `c = 0` (zero 1-particle
   projection) and `c = 2` (unmatched 1-particle normalization; after normalizing states the
   scattering operator for `c ≠ 0` is the same) violate literal equality of `haagRuelleOut` and
   `haagRuelleSMatrixElem`.

## Unproved Remark (`:φ³:`)
Beyond rescaling/normalization (`c • φ`), a nontrivial relatively local field can fail to create
the 1-particle states altogether: in the 4D free massive scalar theory, the Wick cube `:φ³:` is
local and relatively spacelike local to `φ`, yet `:φ³:(f) Ω` lies purely in the 3-particle Fock
sector and has zero 1-particle projection (`E_1(:φ³:(f) Ω) = 0`). The `:φ³:` example is an
unproved remark here rather than a formalized theorem.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: Direct-Sum Bosonic Locality & Embedding Lemmas -/

section BorchersSMatrix
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {bg : WightmanBackground4D H}

private lemma strictPureStarOpSpacelikeComm_directSum {d₁ d₂ : ℕ}
    {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂}
    (hev₁ : Even ρ₁.parity) (hev₂ : Even ρ₂.parity)
    (φ : FieldOnBackground4D bg ρ₁)
    (hcyc₁ : Dense (Submodule.span ℂ
      (localPureStarFieldMonomials φ.toPureWightmanField4D Set.univ) : Set H))
    (ψ : FieldOnBackground4D bg ρ₂)
    (hφ_loc : RelativelyLocal4D φ φ) (hψ_loc : RelativelyLocal4D ψ ψ)
    (hrel : RelativelyLocal4D φ ψ) :
    StrictPureStarOpSpacelikeComm
      (directSumStandardField φ hcyc₁ ψ (iff_of_true hev₁ hev₂)).toPureWightmanField4D := by
  have hs11 : ((-1 : ℂ) ^ (ρ₁.parity * ρ₁.parity)) = 1 := (hev₁.mul_right _).neg_one_pow
  have hs12 : ((-1 : ℂ) ^ (ρ₁.parity * ρ₂.parity)) = 1 := (hev₁.mul_right _).neg_one_pow
  have hs21 : ((-1 : ℂ) ^ (ρ₂.parity * ρ₁.parity)) = 1 := (hev₂.mul_right _).neg_one_pow
  have hs22 : ((-1 : ℂ) ^ (ρ₂.parity * ρ₂.parity)) = 1 := (hev₂.mul_right _).neg_one_pow
  intro b₁ b₂ α₁ α₂ f₁ f₂ hsep u
  have hsep' : StrictSpacelikeSeparated f₁ f₂ := hsep
  have hop_eq (b : Bool) (α : Fin (d₁ + d₂)) (f : TestFn4D) (v : bg.domain) :
      (pureFieldOrAdj (directSumStandardField φ hcyc₁ ψ (iff_of_true hev₁ hev₂)).toPureWightmanField4D b α f v : bg.domain) =
        match finSumFinEquiv.symm α with
        | Sum.inl i => φ.op b i f v
        | Sum.inr j => ψ.op b j f v := by
    cases b <;> cases hα : finSumFinEquiv.symm α <;>
      (simp only [pureFieldOrAdj, Bool.false_eq_true, ↓reduceIte, directSumStandardField,
        FieldOnBackground4D.toStandardWightmanField4D, FieldOnBackground4D.toPureWightmanField4D,
        directSumFieldOnBg, FieldOnBackground4D.op, hα]; rfl)
  rw [sub_eq_zero]
  refine (hop_eq b₁ α₁ f₁ _).trans ((?_ : _ = _).trans (hop_eq b₂ α₂ f₂ _).symm)
  rw [hop_eq b₂ α₂ f₂ u, hop_eq b₁ α₁ f₁ u]
  refine Subtype.ext (congr_arg (Subtype.val : bg.domain → H) ?_)
  cases h₁ : finSumFinEquiv.symm α₁ with
  | inl i₁ =>
    cases h₂ : finSumFinEquiv.symm α₂ with
    | inl i₂ => simpa [hs11] using hφ_loc b₁ b₂ i₁ i₂ f₁ f₂ hsep' u
    | inr j₂ => simpa [hs12] using hrel b₁ b₂ i₁ j₂ f₁ f₂ hsep' u
  | inr j₁ =>
    cases h₂ : finSumFinEquiv.symm α₂ with
    | inl i₂ => simpa [hs21] using relativelyLocal4D_symm hrel b₁ b₂ j₁ i₂ f₁ f₂ hsep' u
    | inr j₂ => simpa [hs22] using hψ_loc b₁ b₂ j₁ j₂ f₁ f₂ hsep' u

private lemma evalPureStarWord_directSum_inr {d₁ d₂ : ℕ}
    {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂}
    (φ : FieldOnBackground4D bg ρ₁)
    (hcyc₁ : Dense (Submodule.span ℂ
      (localPureStarFieldMonomials φ.toPureWightmanField4D Set.univ) : Set H))
    (ψ : FieldOnBackground4D bg ρ₂) (hpar : Even ρ₁.parity ↔ Even ρ₂.parity)
    (w : BorchersWord d₂) :
    evalPureStarWord (directSumStandardField φ hcyc₁ ψ hpar).toPureWightmanField4D
      (w.map fun p => (p.1, finSumFinEquiv (Sum.inr p.2.1), p.2.2)) =
      evalPureStarWord ψ.toPureWightmanField4D w := by
  induction w with
  | nil => rfl
  | cons p w' ih =>
    rcases p with ⟨b, α, f⟩
    simp only [List.map_cons, evalPureStarWord, ih]
    cases b
    · change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inr α)) with
        | Sum.inl i => φ.field i | Sum.inr j => ψ.field j) f _ = ψ.field α f _
      rw [Equiv.symm_apply_apply]
    · change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inr α)) with
        | Sum.inl i => φ.fieldAdj i | Sum.inr j => ψ.fieldAdj j) f _ = ψ.fieldAdj α f _
      rw [Equiv.symm_apply_apply]

private lemma haagRuelleApproxState_directSum_inl {d₁ d₂ : ℕ}
    {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂}
    (φ : FieldOnBackground4D bg ρ₁)
    (hcyc₁ : Dense (Submodule.span ℂ
      (localPureStarFieldMonomials φ.toPureWightmanField4D Set.univ) : Set H))
    (ψ : FieldOnBackground4D bg ρ₂) (hpar : Even ρ₁.parity ↔ Even ρ₂.parity)
    {m : ℝ} (hm : 0 < m) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d₁)
    (h : Fin n → TestFn4D) (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D) (t : ℝ) :
    haagRuelleApproxState (directSumStandardField φ hcyc₁ ψ hpar).toPureWightmanField4D hm
      b (fun i => finSumFinEquiv (Sum.inl (α i))) h χ g t =
      haagRuelleApproxState φ.toPureWightmanField4D hm b α h χ g t := by
  unfold haagRuelleApproxState
  have hmap : (List.ofFn fun i : Fin n => (b i, finSumFinEquiv (m := d₁) (n := d₂) (Sum.inl (α i)), haagRuelleOpFn hm (h i) (χ i) t (g i))) =
      (List.ofFn fun i : Fin n => (b i, α i, haagRuelleOpFn hm (h i) (χ i) t (g i))).map
        (fun p : Bool × Fin d₁ × TestFn4D => (p.1, finSumFinEquiv (m := d₁) (n := d₂) (Sum.inl p.2.1), p.2.2)) := by
    rw [List.map_ofFn]; rfl
  rw [hmap]
  exact evalPureStarWord_directSum_inl φ hcyc₁ ψ hpar _

private lemma haagRuelleApproxState_directSum_inr {d₁ d₂ : ℕ}
    {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂}
    (φ : FieldOnBackground4D bg ρ₁)
    (hcyc₁ : Dense (Submodule.span ℂ
      (localPureStarFieldMonomials φ.toPureWightmanField4D Set.univ) : Set H))
    (ψ : FieldOnBackground4D bg ρ₂) (hpar : Even ρ₁.parity ↔ Even ρ₂.parity)
    {m : ℝ} (hm : 0 < m) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d₂)
    (h : Fin n → TestFn4D) (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D) (t : ℝ) :
    haagRuelleApproxState (directSumStandardField φ hcyc₁ ψ hpar).toPureWightmanField4D hm
      b (fun i => finSumFinEquiv (Sum.inr (α i))) h χ g t =
      haagRuelleApproxState ψ.toPureWightmanField4D hm b α h χ g t := by
  unfold haagRuelleApproxState
  have hmap : (List.ofFn fun i : Fin n => (b i, finSumFinEquiv (m := d₁) (n := d₂) (Sum.inr (α i)), haagRuelleOpFn hm (h i) (χ i) t (g i))) =
      (List.ofFn fun i : Fin n => (b i, α i, haagRuelleOpFn hm (h i) (χ i) t (g i))).map
        (fun p : Bool × Fin d₂ × TestFn4D => (p.1, finSumFinEquiv (m := d₁) (n := d₂) (Sum.inr p.2.1), p.2.2)) := by
    rw [List.map_ofFn]; rfl
  rw [hmap]
  exact congr_arg Subtype.val (evalPureStarWord_directSum_inr φ hcyc₁ ψ hpar _)

/-! ### Section 2: 4D Borchers-Class Asymptotic State & `S`-Matrix Equality -/

/-- **4D Borchers-Class Asymptotic State Equality (`borchers_asymptotic_states_eq`):**
Let `φ, ψ` be two bosonic fields (`Even ρ₁.parity`, `Even ρ₂.parity`) on a shared
`WightmanBackground4D H` with isolated mass shell `0 < m < M` and unique translation-invariant
vacuum ray `ℂ Ω`, such that `φ` is vacuum-cyclic, `φ` and `ψ` are each self-local, and
`RelativelyLocal4D φ ψ` holds. Whenever `φ` and `ψ` create the **same 1-particle states**
slot-by-slot from `Ω`, their `n`-particle asymptotic `out` and `in` states coincide identically:
`haagRuelleOut ψ = haagRuelleOut φ` and `haagRuelleIn ψ = haagRuelleIn φ`. -/
theorem borchers_asymptotic_states_eq {d₁ d₂ : ℕ}
    {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂}
    (hev₁ : Even ρ₁.parity) (hev₂ : Even ρ₂.parity)
    (φ : FieldOnBackground4D bg ρ₁)
    (hcyc₁ : Dense (Submodule.span ℂ
      (localPureStarFieldMonomials φ.toPureWightmanField4D Set.univ) : Set H))
    (ψ : FieldOnBackground4D bg ρ₂)
    (hφ_loc : RelativelyLocal4D φ φ) (hψ_loc : RelativelyLocal4D ψ ψ)
    (hrel : RelativelyLocal4D φ ψ)
    {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hiso : HasIsolatedMassShell bg.U bg.U_trans_cont m M)
    (hvac : HasUniqueVacuum (φ.toStandardWightmanField4D hcyc₁))
    {n : ℕ}
    (b₁ : Fin n → Bool) (α₁ : Fin n → Fin d₁) (h₁ : Fin n → TestFn4D)
    (hh₁ : ∀ i, IsMassShellFilter m M (h₁ i)) (χ₁ : Fin n → TimeWindow1D) (g₁ : Fin n → MomProfile3D)
    (b₂ : Fin n → Bool) (α₂ : Fin n → Fin d₂) (h₂ : Fin n → TestFn4D)
    (hh₂ : ∀ i, IsMassShellFilter m M (h₂ i)) (χ₂ : Fin n → TimeWindow1D) (g₂ : Fin n → MomProfile3D)
    (h1p : ∀ i : Fin n,
      haagRuelleOneParticle φ.toPureWightmanField4D hm (b₁ i) (α₁ i) (h₁ i) (χ₁ i) (g₁ i) =
      haagRuelleOneParticle ψ.toPureWightmanField4D hm (b₂ i) (α₂ i) (h₂ i) (χ₂ i) (g₂ i)) :
    haagRuelleOut ψ.toPureWightmanField4D hm b₂ α₂ h₂ χ₂ g₂ =
      haagRuelleOut φ.toPureWightmanField4D hm b₁ α₁ h₁ χ₁ g₁ ∧
    haagRuelleIn ψ.toPureWightmanField4D hm b₂ α₂ h₂ χ₂ g₂ =
      haagRuelleIn φ.toPureWightmanField4D hm b₁ α₁ h₁ χ₁ g₁ := by
  let hpar : Even ρ₁.parity ↔ Even ρ₂.parity := iff_of_true hev₁ hev₂
  let Fsum := directSumStandardField φ hcyc₁ ψ hpar
  have hcomm := strictPureStarOpSpacelikeComm_directSum hev₁ hev₂ φ hcyc₁ ψ hφ_loc hψ_loc hrel
  have hiso_sum : HasIsolatedMassShell Fsum.U Fsum.U_trans_cont m M := hiso
  have hvac_sum : HasUniqueVacuum Fsum := hvac
  have h1p_sum (i : Fin n) :
      haagRuelleOneParticle Fsum.toPureWightmanField4D hm (b₁ i) (finSumFinEquiv (Sum.inl (α₁ i))) (h₁ i) (χ₁ i) (g₁ i) =
      haagRuelleOneParticle Fsum.toPureWightmanField4D hm (b₂ i) (finSumFinEquiv (Sum.inr (α₂ i))) (h₂ i) (χ₂ i) (g₂ i) := by
    have hL : haagRuelleOneParticle Fsum.toPureWightmanField4D hm (b₁ i) (finSumFinEquiv (Sum.inl (α₁ i))) (h₁ i) (χ₁ i) (g₁ i) =
        haagRuelleOneParticle φ.toPureWightmanField4D hm (b₁ i) (α₁ i) (h₁ i) (χ₁ i) (g₁ i) := by
      unfold haagRuelleOneParticle
      cases b₁ i <;>
        (simp only [pureFieldOrAdj, Bool.false_eq_true, ↓reduceIte, Fsum, directSumStandardField,
          FieldOnBackground4D.toStandardWightmanField4D, FieldOnBackground4D.toPureWightmanField4D,
          directSumFieldOnBg, Equiv.symm_apply_apply]; rfl)
    have hR : haagRuelleOneParticle Fsum.toPureWightmanField4D hm (b₂ i) (finSumFinEquiv (Sum.inr (α₂ i))) (h₂ i) (χ₂ i) (g₂ i) =
        haagRuelleOneParticle ψ.toPureWightmanField4D hm (b₂ i) (α₂ i) (h₂ i) (χ₂ i) (g₂ i) := by
      unfold haagRuelleOneParticle
      cases b₂ i <;>
        (simp only [pureFieldOrAdj, Bool.false_eq_true, ↓reduceIte, Fsum, directSumStandardField,
          FieldOnBackground4D.toStandardWightmanField4D, FieldOnBackground4D.toPureWightmanField4D,
          directSumFieldOnBg, Equiv.symm_apply_apply]; rfl)
    rw [hL, hR, h1p i]
  have heq := haagRuelle_eq_of_oneParticle_eq Fsum hcomm hm hmM hiso_sum hvac_sum
    b₁ (fun i => finSumFinEquiv (Sum.inl (α₁ i))) h₁ hh₁ χ₁ g₁
    b₂ (fun i => finSumFinEquiv (Sum.inr (α₂ i))) h₂ hh₂ χ₂ g₂ h1p_sum
  have hfun_inl : haagRuelleApproxState Fsum.toPureWightmanField4D hm b₁ (fun i => finSumFinEquiv (Sum.inl (α₁ i))) h₁ χ₁ g₁ =
      haagRuelleApproxState φ.toPureWightmanField4D hm b₁ α₁ h₁ χ₁ g₁ :=
    funext fun t => haagRuelleApproxState_directSum_inl φ hcyc₁ ψ hpar hm b₁ α₁ h₁ χ₁ g₁ t
  have hfun_inr : haagRuelleApproxState Fsum.toPureWightmanField4D hm b₂ (fun i => finSumFinEquiv (Sum.inr (α₂ i))) h₂ χ₂ g₂ =
      haagRuelleApproxState ψ.toPureWightmanField4D hm b₂ α₂ h₂ χ₂ g₂ :=
    funext fun t => haagRuelleApproxState_directSum_inr φ hcyc₁ ψ hpar hm b₂ α₂ h₂ χ₂ g₂ t
  unfold haagRuelleOut haagRuelleIn at heq ⊢
  rw [hfun_inl, hfun_inr] at heq
  exact ⟨heq.1.symm, heq.2.symm⟩

/-- **4D Borchers-Class `S`-Matrix Equality (`borchers_s_matrix_eq`):**
Under the hypotheses of `borchers_asymptotic_states_eq`, whenever the `out` slots and `in` slots
of `φ` and `ψ` match on 1-particle states, all scattering matrix elements coincide identically:
`haagRuelleSMatrixElem ψ = haagRuelleSMatrixElem φ` (defined between `ran Ω_-` and `ran Ω_+`,
i.e., as `Ω_+^* Ω_- : ℱ → ℱ`, without assuming asymptotic completeness). -/
theorem borchers_s_matrix_eq {d₁ d₂ : ℕ}
    {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂}
    (hev₁ : Even ρ₁.parity) (hev₂ : Even ρ₂.parity)
    (φ : FieldOnBackground4D bg ρ₁)
    (hcyc₁ : Dense (Submodule.span ℂ
      (localPureStarFieldMonomials φ.toPureWightmanField4D Set.univ) : Set H))
    (ψ : FieldOnBackground4D bg ρ₂)
    (hφ_loc : RelativelyLocal4D φ φ) (hψ_loc : RelativelyLocal4D ψ ψ)
    (hrel : RelativelyLocal4D φ ψ)
    {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hiso : HasIsolatedMassShell bg.U bg.U_trans_cont m M)
    (hvac : HasUniqueVacuum (φ.toStandardWightmanField4D hcyc₁))
    {n₁ n₂ : ℕ}
    (b₁ : Fin n₁ → Bool) (α₁ : Fin n₁ → Fin d₁) (h₁ : Fin n₁ → TestFn4D)
    (hh₁ : ∀ i, IsMassShellFilter m M (h₁ i)) (χ₁ : Fin n₁ → TimeWindow1D) (g₁ : Fin n₁ → MomProfile3D)
    (b₁' : Fin n₁ → Bool) (α₁' : Fin n₁ → Fin d₂) (h₁' : Fin n₁ → TestFn4D)
    (hh₁' : ∀ i, IsMassShellFilter m M (h₁' i)) (χ₁' : Fin n₁ → TimeWindow1D) (g₁' : Fin n₁ → MomProfile3D)
    (h1p_out : ∀ i : Fin n₁,
      haagRuelleOneParticle φ.toPureWightmanField4D hm (b₁ i) (α₁ i) (h₁ i) (χ₁ i) (g₁ i) =
      haagRuelleOneParticle ψ.toPureWightmanField4D hm (b₁' i) (α₁' i) (h₁' i) (χ₁' i) (g₁' i))
    (b₂ : Fin n₂ → Bool) (α₂ : Fin n₂ → Fin d₁) (h₂ : Fin n₂ → TestFn4D)
    (hh₂ : ∀ i, IsMassShellFilter m M (h₂ i)) (χ₂ : Fin n₂ → TimeWindow1D) (g₂ : Fin n₂ → MomProfile3D)
    (b₂' : Fin n₂ → Bool) (α₂' : Fin n₂ → Fin d₂) (h₂' : Fin n₂ → TestFn4D)
    (hh₂' : ∀ i, IsMassShellFilter m M (h₂' i)) (χ₂' : Fin n₂ → TimeWindow1D) (g₂' : Fin n₂ → MomProfile3D)
    (h1p_in : ∀ i : Fin n₂,
      haagRuelleOneParticle φ.toPureWightmanField4D hm (b₂ i) (α₂ i) (h₂ i) (χ₂ i) (g₂ i) =
      haagRuelleOneParticle ψ.toPureWightmanField4D hm (b₂' i) (α₂' i) (h₂' i) (χ₂' i) (g₂' i)) :
    haagRuelleSMatrixElem ψ.toPureWightmanField4D hm b₁' α₁' h₁' χ₁' g₁' b₂' α₂' h₂' χ₂' g₂' =
      haagRuelleSMatrixElem φ.toPureWightmanField4D hm b₁ α₁ h₁ χ₁ g₁ b₂ α₂ h₂ χ₂ g₂ := by
  have hout := (borchers_asymptotic_states_eq hev₁ hev₂ φ hcyc₁ ψ hφ_loc hψ_loc hrel hm hmM hiso hvac
    b₁ α₁ h₁ hh₁ χ₁ g₁ b₁' α₁' h₁' hh₁' χ₁' g₁' h1p_out).1
  have hin := (borchers_asymptotic_states_eq hev₁ hev₂ φ hcyc₁ ψ hφ_loc hψ_loc hrel hm hmM hiso hvac
    b₂ α₂ h₂ hh₂ χ₂ g₂ b₂' α₂' h₂' hh₂' χ₂' g₂' h1p_in).2
  unfold haagRuelleSMatrixElem
  rw [hout, hin]

/-! ### Section 3: Necessity of Matching 1-Particle States (Explicit Counterexamples) -/

/-- Real scalar multiple `c • φ` of a `FieldOnBackground4D bg ρ`, preserving adjoint pairing,
Poincaré covariance, weak continuity, and relative spacelike locality with `φ`. -/
def scaleFieldOnBg {d : ℕ} {ρ : SpinorRep d} (c : ℝ) (φ : FieldOnBackground4D bg ρ) :
    FieldOnBackground4D bg ρ where
  field α := (c : ℂ) • φ.field α
  fieldAdj α := (c : ℂ) • φ.fieldAdj α
  field_adj_inner α f u v := by
    change ⟪(c : ℂ) • (φ.field α f u : H), (v : H)⟫_ℂ = ⟪(u : H), (c : ℂ) • (φ.fieldAdj α (conjTestFn f) v : H)⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, φ.field_adj_inner]
  poincare_covariant g α f u := by
    change bg.U g ((c : ℂ) • (φ.field α f u : H)) =
      ∑ β : Fin d, (ρ.toRealRep g.rot⁻¹ α β) • ((c : ℂ) • (φ.field β (poincareTestAct g f) _ : H))
    rw [map_smul, φ.poincare_covariant, Finset.smul_sum]
    refine Finset.sum_congr rfl fun β _ => by rw [smul_comm]
  field_weak_continuous α u v := by
    have hfun : (fun f : TestFn4D => ⟪(u : H), ((c : ℂ) • φ.field α f v : H)⟫_ℂ) =
        fun f => (c : ℂ) * ⟪(u : H), (φ.field α f v : H)⟫_ℂ := funext fun f => inner_smul_right _ _ _
    exact hfun ▸ continuous_const.mul (φ.field_weak_continuous α u v)

lemma relativelyLocal4D_scaleField {d : ℕ} {ρ : SpinorRep d} (c : ℝ)
    (φ : FieldOnBackground4D bg ρ) (hloc : RelativelyLocal4D φ φ) :
    RelativelyLocal4D φ (scaleFieldOnBg c φ) ∧
    RelativelyLocal4D (scaleFieldOnBg c φ) (scaleFieldOnBg c φ) := by
  have hop (b : Bool) (α : Fin d) (f : TestFn4D) (u : bg.domain) :
      (scaleFieldOnBg c φ).op b α f u = (c : ℂ) • φ.op b α f u := by
    cases b <;> rfl
  refine ⟨fun b₁ b₂ α β f g hsep u => ?_, fun b₁ b₂ α β f g hsep u => ?_⟩
  · rw [hop, hop, map_smul, hloc b₁ b₂ α β f g hsep u, smul_comm]
  · rw [hop, hop, hop, hop, map_smul, map_smul, hloc b₁ b₂ α β f g hsep u]
    rw [smul_smul, smul_smul, smul_smul, smul_smul]; congr 1; ring

private lemma evalPureStarWord_scaleField {d : ℕ} {ρ : SpinorRep d} (c : ℝ)
    (φ : FieldOnBackground4D bg ρ) :
    ∀ (w : BorchersWord d),
      (evalPureStarWord (scaleFieldOnBg c φ).toPureWightmanField4D w : H) =
        ((c : ℂ) ^ w.length) • (evalPureStarWord φ.toPureWightmanField4D w : H)
  | [] => by simp only [evalPureStarWord, List.length_nil, pow_zero, one_smul]; rfl
  | (b, α, f) :: w => by
    have ih := evalPureStarWord_scaleField c φ w
    let v : bg.domain := evalPureStarWord φ.toPureWightmanField4D w
    have hdom : (evalPureStarWord (scaleFieldOnBg c φ).toPureWightmanField4D w : bg.domain) =
        ((c : ℂ) ^ w.length) • v := Subtype.ext ih
    simp only [evalPureStarWord, List.length_cons, pow_succ']
    cases b
    · change ((c : ℂ) • (φ.field α f (evalPureStarWord (scaleFieldOnBg c φ).toPureWightmanField4D w : bg.domain) : H)) = _
      rw [hdom, (φ.field α f).map_smul, Submodule.coe_smul_of_tower, smul_smul]; rfl
    · change ((c : ℂ) • (φ.fieldAdj α f (evalPureStarWord (scaleFieldOnBg c φ).toPureWightmanField4D w : bg.domain) : H)) = _
      rw [hdom, (φ.fieldAdj α f).map_smul, Submodule.coe_smul_of_tower, smul_smul]; rfl

/-- **Necessity of Matching 1-Particle Labels & Normalization
(`borchers_relative_locality_insufficient_without_oneParticle_match`):**
Relative spacelike locality alone does not yield literal equality of `haagRuelleOut`, `haagRuelleIn`,
or `haagRuelleSMatrixElem` — the 1-particle labels and normalization must match. For any local
bosonic field `φ` possessing a nonzero 1-particle state `Φ₁ ≠ 0` and any real scalar `c ≠ 1` with
`c ^ 2 ≠ 1` (e.g., `c = 0`, which has zero 1-particle projection, or `c = 2`, a pure rescaling
whose normalized scattering operator agrees with `φ`'s while its unnormalized states and matrix
elements differ by factors of `c` and `c ^ 2`):
1. `ψ := scaleFieldOnBg c φ` is self-local and relatively spacelike local to `φ`;
2. for `n = 1`, `haagRuelleOut ψ = (c : ℂ) • haagRuelleOut φ ≠ haagRuelleOut φ`;
3. the 1-to-1 `S`-matrix element strictly differs:
   `haagRuelleSMatrixElem ψ ≠ haagRuelleSMatrixElem φ`. -/
theorem borchers_relative_locality_insufficient_without_oneParticle_match
    {d : ℕ} {ρ : SpinorRep d}
    (φ : FieldOnBackground4D bg ρ)
    (hcyc : Dense (Submodule.span ℂ
      (localPureStarFieldMonomials φ.toPureWightmanField4D Set.univ) : Set H))
    (hloc : RelativelyLocal4D φ φ)
    {m M : ℝ} (hm : 0 < m)
    (hiso : HasIsolatedMassShell bg.U bg.U_trans_cont m M)
    (b₀ : Bool) (α₀ : Fin d) {h₀ : TestFn4D} (hh₀ : IsMassShellFilter m M h₀)
    (χ₀ : TimeWindow1D) (g₀ : MomProfile3D)
    (hne0 : haagRuelleOneParticle φ.toPureWightmanField4D hm b₀ α₀ h₀ χ₀ g₀ ≠ 0)
    (c : ℝ) (hc1 : c ≠ 1) (hc_sq : c ^ 2 ≠ 1) :
    let ψ := scaleFieldOnBg c φ
    RelativelyLocal4D φ ψ ∧ RelativelyLocal4D ψ ψ ∧
    haagRuelleOut ψ.toPureWightmanField4D hm (fun _ : Fin 1 => b₀) (fun _ => α₀) (fun _ => h₀) (fun _ => χ₀) (fun _ => g₀) ≠
      haagRuelleOut φ.toPureWightmanField4D hm (fun _ : Fin 1 => b₀) (fun _ => α₀) (fun _ => h₀) (fun _ => χ₀) (fun _ => g₀) ∧
    haagRuelleSMatrixElem ψ.toPureWightmanField4D hm
      (fun _ : Fin 1 => b₀) (fun _ => α₀) (fun _ => h₀) (fun _ => χ₀) (fun _ => g₀)
      (fun _ : Fin 1 => b₀) (fun _ => α₀) (fun _ => h₀) (fun _ => χ₀) (fun _ => g₀) ≠
    haagRuelleSMatrixElem φ.toPureWightmanField4D hm
      (fun _ : Fin 1 => b₀) (fun _ => α₀) (fun _ => h₀) (fun _ => χ₀) (fun _ => g₀)
      (fun _ : Fin 1 => b₀) (fun _ => α₀) (fun _ => h₀) (fun _ => χ₀) (fun _ => g₀) := by
  intro ψ
  let Fφ := φ.toStandardWightmanField4D hcyc
  have h1p_const_φ (t : ℝ) :
      haagRuelleApproxState φ.toPureWightmanField4D hm (fun _ : Fin 1 => b₀) (fun _ => α₀)
        (fun _ => h₀) (fun _ => χ₀) (fun _ => g₀) t =
        haagRuelleOneParticle φ.toPureWightmanField4D hm b₀ α₀ h₀ χ₀ g₀ := by
    change (pureFieldOrAdj Fφ.toPureWightmanField4D b₀ α₀ (haagRuelleOpFn hm h₀ χ₀ t g₀) ⟨Fφ.Ω, Fφ.Ω_mem_domain⟩ : H) = _
    exact filtered_packet_vac_const Fφ hm hiso b₀ α₀ hh₀ χ₀ g₀ t
  have h1p_const_ψ (t : ℝ) :
      haagRuelleApproxState ψ.toPureWightmanField4D hm (fun _ : Fin 1 => b₀) (fun _ => α₀)
        (fun _ => h₀) (fun _ => χ₀) (fun _ => g₀) t =
        (c : ℂ) • haagRuelleOneParticle φ.toPureWightmanField4D hm b₀ α₀ h₀ χ₀ g₀ := by
    unfold haagRuelleApproxState
    rw [evalPureStarWord_scaleField c φ, List.length_ofFn, pow_one]
    exact congr_arg ((c : ℂ) • ·) (h1p_const_φ t)
  have hφ_out : haagRuelleOut φ.toPureWightmanField4D hm (fun _ : Fin 1 => b₀) (fun _ => α₀)
      (fun _ => h₀) (fun _ => χ₀) (fun _ => g₀) =
      haagRuelleOneParticle φ.toPureWightmanField4D hm b₀ α₀ h₀ χ₀ g₀ := by
    unfold haagRuelleOut; rw [funext h1p_const_φ]; exact tendsto_nhds_unique
      (tendsto_nhds_limUnder ⟨_, tendsto_const_nhds⟩) tendsto_const_nhds
  have hφ_in : haagRuelleIn φ.toPureWightmanField4D hm (fun _ : Fin 1 => b₀) (fun _ => α₀)
      (fun _ => h₀) (fun _ => χ₀) (fun _ => g₀) =
      haagRuelleOneParticle φ.toPureWightmanField4D hm b₀ α₀ h₀ χ₀ g₀ := by
    unfold haagRuelleIn; rw [funext h1p_const_φ]; exact tendsto_nhds_unique
      (tendsto_nhds_limUnder ⟨_, tendsto_const_nhds⟩) tendsto_const_nhds
  have hψ_out : haagRuelleOut ψ.toPureWightmanField4D hm (fun _ : Fin 1 => b₀) (fun _ => α₀)
      (fun _ => h₀) (fun _ => χ₀) (fun _ => g₀) =
      (c : ℂ) • haagRuelleOneParticle φ.toPureWightmanField4D hm b₀ α₀ h₀ χ₀ g₀ := by
    unfold haagRuelleOut; rw [funext h1p_const_ψ]; exact tendsto_nhds_unique
      (tendsto_nhds_limUnder ⟨_, tendsto_const_nhds⟩) tendsto_const_nhds
  have hψ_in : haagRuelleIn ψ.toPureWightmanField4D hm (fun _ : Fin 1 => b₀) (fun _ => α₀)
      (fun _ => h₀) (fun _ => χ₀) (fun _ => g₀) =
      (c : ℂ) • haagRuelleOneParticle φ.toPureWightmanField4D hm b₀ α₀ h₀ χ₀ g₀ := by
    unfold haagRuelleIn; rw [funext h1p_const_ψ]; exact tendsto_nhds_unique
      (tendsto_nhds_limUnder ⟨_, tendsto_const_nhds⟩) tendsto_const_nhds
  obtain ⟨hrel_c, hself_c⟩ := relativelyLocal4D_scaleField c φ hloc
  refine ⟨hrel_c, hself_c, ?_, ?_⟩
  · rw [hψ_out, hφ_out]
    intro heq
    have hsub : ((c : ℂ) - 1) • haagRuelleOneParticle φ.toPureWightmanField4D hm b₀ α₀ h₀ χ₀ g₀ = 0 := by
      rw [sub_smul, one_smul, heq, sub_self]
    have hc1C : (c : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hc1)
    exact hne0 ((smul_eq_zero.mp hsub).resolve_left hc1C)
  · unfold haagRuelleSMatrixElem
    rw [hψ_out, hψ_in, hφ_out, hφ_in, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    intro heq
    have hinner_ne : ⟪haagRuelleOneParticle φ.toPureWightmanField4D hm b₀ α₀ h₀ χ₀ g₀,
        haagRuelleOneParticle φ.toPureWightmanField4D hm b₀ α₀ h₀ χ₀ g₀⟫_ℂ ≠ 0 :=
      fun h0 => hne0 (inner_self_eq_zero.mp h0)
    have hmul : (((c ^ 2 : ℝ) : ℂ) - 1) * ⟪haagRuelleOneParticle φ.toPureWightmanField4D hm b₀ α₀ h₀ χ₀ g₀,
        haagRuelleOneParticle φ.toPureWightmanField4D hm b₀ α₀ h₀ χ₀ g₀⟫_ℂ = 0 := by
      push_cast; linear_combination heq
    have hcsqC : ((c ^ 2 : ℝ) : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hc_sq)
    exact hinner_ne ((mul_eq_zero.mp hmul).resolve_left hcsqC)

end BorchersSMatrix
end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
