/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.ExactCoupleSpectralSequence
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.InverseTower
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Filtration, `E_∞`, and Boardman–Adams Tower Convergence

Constructs the descending filtration `F^s A_n = im(i^s : D s (n + s) →ₗ D 0 n)` on `A_n = D 0 n`,
permanent cycles `Z_∞ = ⋂_m Z_m`, ultimate boundaries `B_∞ = ⋃_m B_m`, and `E_∞ = Z_∞ / B_∞`
with the canonical `R`-linear map `filtrationToEInfty : F^s A_n / F^{s+1} A_n →ₗ[R] E_∞ s (n + s)`.

Proves:
- Under `IsHalfPlane C` (`E s t = 0` for `s < 0`), `filtrationToEInfty` is injective and
  `B_∞ s t = B_{s+1} s t` for `s : ℕ`.
- Boardman–Adams strong convergence (`strong_convergence_filtration_equiv_EInfty`,
  `pageEInfty_equiv_pageE_of_finite_E2`): if `IsHalfPlane C`, `lim_r D (s + 1 + r) (n + s + r) = 0`,
  and `∀ u v, Finite (E_2 u v)`, then `lim¹` of the derived kernel tower vanishes via
  Mittag–Leffler, giving `F^s A_n / F^{s+1} A_n ≃ₗ[R] E_∞ s (n + s)` and `E_∞ s t ≃ₗ[R] E_r s t`
  for sufficiently large `r`.
- Vanishing-line collapse (`pageEInfty_equiv_pageE2_of_collapse`) and finite cardinality product
  formula `|A_n| = ∏_{s < s₀} |E_∞^{s, n+s}|`.
-/

noncomputable section

universe u v

namespace SymmetryPhysics.Topology.GeometricBordism.TowerConvergence

open SymmetryPhysics.Topology.GeometricBordism.ExactCouple
open BigradedExactCouple

section FiltrationAndEInfty

variable {R : Type u} [CommRing R]

/-- The `s`-th filtration stage `F^s A_n = im(i^s : D s (n + s) →ₗ D 0 n)` of `A_n = D 0 n`. -/
def filtration (C : BigradedExactCouple.{u, v} R 0) (n : ℤ) (s : ℕ) : Submodule R (C.D 0 n) :=
  LinearMap.range (C.iIter s 0 n)

lemma filtration_antitone (C : BigradedExactCouple.{u, v} R 0) (n : ℤ) :
    Antitone (filtration C n) :=
  antitone_nat_of_succ_le fun s => C.range_iIter_antitone s 0 n

lemma filtration_zero (C : BigradedExactCouple.{u, v} R 0) (n : ℤ) : filtration C n 0 = ⊤ := by
  ext x; simp only [filtration, LinearMap.mem_range, Submodule.mem_top, iff_true]
  exact ⟨C.dCast (by omega) (by omega) x, by
    change C.dCast (by omega) (by omega) (C.dCast (by omega) (by omega) x) = x; simp⟩

/-- The associated graded piece `F^s A_n / F^{s+1} A_n`. -/
abbrev filtrationGraded (C : BigradedExactCouple.{u, v} R 0) (n : ℤ) (s : ℕ) : Type v :=
  (filtration C n s) ⧸ (Submodule.comap (filtration C n s).subtype (filtration C n (s + 1)))

/-- Permanent cycles `Z_∞ s t = ⋂_m Z_{m+1} s t`. -/
def cyclesInfty (C : BigradedExactCouple.{u, v} R 0) (s t : ℤ) : Submodule R (C.E s t) :=
  ⨅ m : ℕ, C.cycles m s t

/-- Ultimate boundaries `B_∞ s t = ⋃_m B_{m+1} s t`. -/
def boundariesInfty (C : BigradedExactCouple.{u, v} R 0) (s t : ℤ) : Submodule R (C.E s t) :=
  ⨆ m : ℕ, C.boundaries m s t

lemma boundariesInfty_le_cyclesInfty (C : BigradedExactCouple.{u, v} R 0) (s t : ℤ) :
    boundariesInfty C s t ≤ cyclesInfty C s t :=
  iSup_le fun m => le_iInf fun n => C.boundaries_le_cycles m n s t

/-- The `E_∞`-page `E_∞ s t = Z_∞ s t / B_∞ s t`. -/
abbrev pageEInfty (C : BigradedExactCouple.{u, v} R 0) (s t : ℤ) : Type v :=
  (cyclesInfty C s t) ⧸ (Submodule.comap (cyclesInfty C s t).subtype (boundariesInfty C s t))

lemma j₀_mem_cyclesInfty (C : BigradedExactCouple.{u, v} R 0) (s t : ℤ) (x : C.D s t) :
    C.j₀ s t x ∈ cyclesInfty C s t := by
  rw [cyclesInfty, Submodule.mem_iInf]; intro m; exact C.j₀_mem_cycles m s t x

/-- Half-plane condition for a descending tower: `E_1^{s, t} = 0` for all `s < 0`. -/
def IsHalfPlane (C : BigradedExactCouple.{u, v} R 0) : Prop :=
  ∀ s : ℤ, s < 0 → ∀ t : ℤ, Subsingleton (C.E s t)

lemma IsHalfPlane.i_bijective {C : BigradedExactCouple.{u, v} R 0} (hHP : IsHalfPlane C)
    {s : ℤ} (hs : s < 0) (t : ℤ) : Function.Bijective (C.i s t) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, ← C.exact_ki s t]
    have := hHP s hs (t + 1)
    ext x; simp only [LinearMap.mem_range, Submodule.mem_bot]
    exact ⟨fun ⟨e, he⟩ => by rw [Subsingleton.elim e 0, map_zero] at he; exact he.symm,
      fun hx => ⟨0, by rw [map_zero, hx]⟩⟩
  · rw [← LinearMap.range_eq_top, C.exact_ij s t]
    have := hHP (s + (0 : ℕ)) (by omega) (t + (0 : ℕ))
    ext x; simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
    exact Subsingleton.elim _ _

lemma IsHalfPlane.ker_iIterFrom_eq {C : BigradedExactCouple.{u, v} R 0} (hHP : IsHalfPlane C)
    (s : ℕ) (t : ℤ) {m : ℕ} (hm : s ≤ m) :
    LinearMap.ker (C.iIterFrom m s t) = LinearMap.ker (C.iIterFrom s s t) := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [← ih]; ext x
    simp only [LinearMap.mem_ker, C.iIterFrom_succ]
    have hinj := (hHP.i_bijective (s := (s : ℤ) - ((k + 1 : ℕ) : ℤ)) (by omega)
      (t - ((k + 1 : ℕ) : ℤ))).1
    rw [map_eq_zero_iff _ hinj, map_eq_zero_iff _ (C.dCast _ _).injective]

lemma IsHalfPlane.boundaries_eq_of_ge {C : BigradedExactCouple.{u, v} R 0} (hHP : IsHalfPlane C)
    (s : ℕ) (t : ℤ) {m : ℕ} (hm : s ≤ m) :
    C.boundaries m s t = C.boundaries s s t := by
  simp only [boundaries, hHP.ker_iIterFrom_eq s t hm]

lemma IsHalfPlane.boundariesInfty_eq {C : BigradedExactCouple.{u, v} R 0} (hHP : IsHalfPlane C)
    (s : ℕ) (t : ℤ) : boundariesInfty C s t = C.boundaries s s t := by
  refine le_antisymm (iSup_le fun m => ?_) (le_iSup (fun m => C.boundaries m s t) s)
  rcases le_total m s with h | h
  · exact C.boundaries_monotone s t h
  · rw [hHP.boundaries_eq_of_ge s t h]

/-! ### Canonical Map `F^s A_n / F^{s+1} A_n →ₗ E_∞ s (n + s)` -/

/-- Auxiliary lift of `j₀` on `D (0 + s) (n + s)` into `E_∞ s (n + s)`. -/
def filtrationToEInftyPre (C : BigradedExactCouple.{u, v} R 0) (n : ℤ) (s : ℕ) :
    C.D (0 + s) (n + s) →ₗ[R] pageEInfty C s (n + s) :=
  (Submodule.mkQ _).comp
    ({ toFun := fun x =>
        ⟨C.j₀ s (n + s) (C.dCast (by omega) (by omega) x), j₀_mem_cyclesInfty C s (n + s) _⟩
       map_add' := fun _ _ => Subtype.ext (by simp)
       map_smul' := fun _ _ => Subtype.ext (by simp) } :
      C.D (0 + s) (n + s) →ₗ[R] cyclesInfty C s (n + s))

lemma ker_iIter_le_ker_filtrationToEInftyPre (C : BigradedExactCouple.{u, v} R 0) (n : ℤ) (s : ℕ) :
    LinearMap.ker (C.iIter s 0 n) ≤ LinearMap.ker (filtrationToEInftyPre C n s) := by
  intro x hx
  rw [LinearMap.mem_ker, filtrationToEInftyPre, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  change C.j₀ s (n + s) (C.dCast (by omega) (by omega) x) ∈ boundariesInfty C s (n + s)
  refine le_iSup (fun m => C.boundaries m s (n + s)) s ⟨C.dCast (by omega) (by omega) x, ?_, rfl⟩
  change C.dCast (by omega) (by omega) x ∈ LinearMap.ker (C.iIterFrom s s (n + s))
  rw [LinearMap.mem_ker, iIterFrom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    dCast_dCast, C.iIter_dCast s (s₁ := 0) (t₁ := n) (s₂ := (s : ℤ) - s) (t₂ := n + s - s)
      (by omega) (by omega), hx, map_zero]

/-- Auxiliary map `F^s A_n →ₗ[R] E_∞ s (n + s)` before quotienting by `F^{s+1} A_n`. -/
def filtrationToEInftyStage (C : BigradedExactCouple.{u, v} R 0) (n : ℤ) (s : ℕ) :
    filtration C n s →ₗ[R] pageEInfty C s (n + s) :=
  (Submodule.liftQ (LinearMap.ker (C.iIter s 0 n)) (filtrationToEInftyPre C n s)
    (ker_iIter_le_ker_filtrationToEInftyPre C n s)).comp
      (LinearMap.quotKerEquivRange (C.iIter s 0 n)).symm.toLinearMap

lemma filtrationToEInftyStage_apply (C : BigradedExactCouple.{u, v} R 0) (n : ℤ) (s : ℕ)
    (x : C.D (0 + s) (n + s)) :
    filtrationToEInftyStage C n s ⟨C.iIter s 0 n x, ⟨x, rfl⟩⟩ =
      filtrationToEInftyPre C n s x := by
  have h := (LinearMap.quotKerEquivRange (C.iIter s 0 n)).symm_apply_apply (Submodule.Quotient.mk x)
  change Submodule.liftQ (LinearMap.ker (C.iIter s 0 n)) (filtrationToEInftyPre C n s)
    (ker_iIter_le_ker_filtrationToEInftyPre C n s)
    ((LinearMap.quotKerEquivRange (C.iIter s 0 n)).symm
      (LinearMap.quotKerEquivRange (C.iIter s 0 n) (Submodule.Quotient.mk x))) =
    filtrationToEInftyPre C n s x
  rw [h, Submodule.liftQ_apply]

/-- Canonical `R`-linear map `F^s A_n / F^{s+1} A_n →ₗ[R] E_∞ s (n + s)`. -/
def filtrationToEInfty (C : BigradedExactCouple.{u, v} R 0) (n : ℤ) (s : ℕ) :
    filtrationGraded C n s →ₗ[R] pageEInfty C s (n + s) :=
  Submodule.liftQ _ (filtrationToEInftyStage C n s) (by
    rintro ⟨y, hy⟩ ⟨w, hw⟩; dsimp at hw; rw [C.iIter_succ_right] at hw
    have hEq : (⟨y, hy⟩ : filtration C n s) =
        ⟨C.iIter s 0 n (C.i (0 + s) (n + s) (C.dCast (by omega) (by omega) w)), ⟨_, rfl⟩⟩ :=
      Subtype.ext hw.symm
    rw [LinearMap.mem_ker, hEq, filtrationToEInftyStage_apply, filtrationToEInftyPre,
      LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change C.j₀ s (n + s) (C.dCast (by omega) (by omega) (C.i (0 + s) (n + s) _)) ∈
      boundariesInfty C s (n + s)
    rw [← C.i_dCast (s₁ := 0 + s) (t₁ := n + s) (s₂ := s) (t₂ := n + s) (by omega) (by omega),
      C.j₀_comp_i]
    exact Submodule.zero_mem _)

/-- Under `IsHalfPlane C`, `filtrationToEInfty C n s` is injective. -/
theorem filtrationToEInfty_injective (C : BigradedExactCouple.{u, v} R 0) (hHP : IsHalfPlane C)
    (n : ℤ) (s : ℕ) : Function.Injective (filtrationToEInfty C n s) := by
  rw [← LinearMap.ker_eq_bot]; ext q
  refine Submodule.Quotient.induction_on _ q fun ⟨y, x, hxy⟩ => ?_
  simp only [LinearMap.mem_ker, filtrationToEInfty, Submodule.liftQ_apply, Submodule.mem_bot,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
  constructor
  · intro h0
    have hEq : (⟨y, ⟨x, hxy⟩⟩ : filtration C n s) = ⟨C.iIter s 0 n x, ⟨x, rfl⟩⟩ :=
      Subtype.ext hxy.symm
    rw [hEq, filtrationToEInftyStage_apply, filtrationToEInftyPre, LinearMap.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    change C.j₀ s (n + s) (C.dCast (by omega) (by omega) x) ∈ boundariesInfty C s (n + s) at h0
    rw [hHP.boundariesInfty_eq s (n + s)] at h0
    rcases h0 with ⟨x', hx', hxx'⟩
    have hsub : C.dCast (by omega) (by omega) x - x' ∈ LinearMap.range (C.i s (n + s)) := by
      rw [C.exact_ij₀, LinearMap.mem_ker, map_sub, hxx', sub_self]
    rcases hsub with ⟨w, hw⟩
    refine ⟨C.dCast (by omega) (by omega) w, ?_⟩
    rw [C.iIter_succ_right, ← hxy]
    have hx'0 : C.iIter s 0 n (C.dCast (by omega) (by omega) x') = 0 := by
      have h1 := congrArg (C.dCast (s₁ := (s : ℤ) - s) (t₁ := n + s - s)
        (s₂ := 0) (t₂ := n) (by omega) (by omega)) (hx' : C.iIterFrom s s (n + s) x' = 0)
      simp only [iIterFrom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_zero] at h1
      rw [← C.iIter_dCast s (s₁ := (s : ℤ) - s) (t₁ := n + s - s) (s₂ := 0) (t₂ := n)
        (by omega) (by omega), dCast_dCast] at h1
      exact h1
    have hci : C.i (0 + s) (n + s) (C.dCast (by omega) (by omega) w) =
        x - C.dCast (by omega) (by omega) x' := by
      rw [C.i_dCast (s₁ := s) (t₁ := n + s) (s₂ := 0 + s) (t₂ := n + s) (by omega) (by omega),
        hw, map_sub, dCast_dCast, dCast_self]
    rw [dCast_dCast, hci, map_sub, hx'0, sub_zero]
  · rintro ⟨w, hw⟩
    have : Submodule.Quotient.mk (⟨y, ⟨x, hxy⟩⟩ : filtration C n s) = (0 : filtrationGraded C n s) := by
      rw [Submodule.Quotient.mk_eq_zero]; exact ⟨w, hw⟩
    simpa [filtrationToEInfty] using congrArg (filtrationToEInfty C n s) this

/-- If `⋂_r im(i^r : D (s + 1 + r) (n + s + r) → D (s + 1) (n + s)) = ⊥`, then
`filtrationToEInfty C n s` is surjective. -/
theorem filtrationToEInfty_surjective_of_iInf_range_eq_bot (C : BigradedExactCouple.{u, v} R 0)
    (n : ℤ) (s : ℕ) (hinf : ⨅ r : ℕ, LinearMap.range (C.iIter r (s + 1) (n + s)) = ⊥) :
    Function.Surjective (filtrationToEInfty C n s) := by
  intro q
  refine Submodule.Quotient.induction_on _ q fun ⟨e, he⟩ => ?_
  have hke : C.k s (n + s) e ∈ ⨅ r : ℕ, LinearMap.range (C.iIter r (s + 1) (n + s)) := by
    rw [Submodule.mem_iInf]; intro r
    have he' := he; rw [cyclesInfty, Submodule.mem_iInf] at he'; exact he' r
  rw [hinf, Submodule.mem_bot] at hke
  have hmem : e ∈ LinearMap.range (C.j₀ s (n + s)) := by rw [C.exact_j₀k]; exact hke
  rcases hmem with ⟨x, hx⟩
  let x₀ : C.D (0 + s) (n + s) := C.dCast (by omega) (by omega) x
  refine ⟨Submodule.Quotient.mk ⟨C.iIter s 0 n x₀, ⟨x₀, rfl⟩⟩, ?_⟩
  change filtrationToEInftyStage C n s ⟨C.iIter s 0 n x₀, ⟨x₀, rfl⟩⟩ = _
  rw [filtrationToEInftyStage_apply, filtrationToEInftyPre, LinearMap.comp_apply,
    Submodule.mkQ_apply]
  congr 1; apply Subtype.ext
  change C.j₀ s (n + s) (C.dCast (by omega) (by omega) x₀) = e
  simpa [x₀] using hx

/-! ### Boardman–Adams Conditional and Strong Convergence -/

private lemma derivedD_dCast_val {C : BigradedExactCouple.{u, v} R 0}
    {a b c d : ℤ} (ha : a = c) (hb : b = d) (y : (C.derivedIter 1).D a b) :
    ((C.derivedIter 1).dCast ha hb y).1 = C.dCast ha hb y.1 := by
  subst ha; subst hb; rfl

/-- Stem tower `⋯ → D (s₀ + r + 1) (t₀ + r + 1) → D (s₀ + r) (t₀ + r) → ⋯ → D s₀ t₀`. -/
def stemTower (C : BigradedExactCouple.{u, v} R 0) (s₀ t₀ : ℤ) : InverseTower.{u, v} R where
  obj r := C.D (s₀ + r) (t₀ + r)
  map r := (C.i (s₀ + r) (t₀ + r)).comp (C.dCast (by omega) (by omega)).toLinearMap

/-- Derived stem tower `⋯ → D₂ (s₀ + r + 1) (t₀ + r + 1) → D₂ (s₀ + r) (t₀ + r)`. -/
def derivedStemTower (C : BigradedExactCouple.{u, v} R 0) (s₀ t₀ : ℤ) : InverseTower.{u, v} R where
  obj r := (C.derivedIter 1).D (s₀ + r) (t₀ + r)
  map r := ((C.derivedIter 1).i (s₀ + r) (t₀ + r)).comp
    ((C.derivedIter 1).dCast (by omega) (by omega)).toLinearMap

lemma lim_derivedStemTower_subsingleton (C : BigradedExactCouple.{u, v} R 0) (s₀ t₀ : ℤ)
    (hlim : Subsingleton (stemTower C s₀ t₀).lim) :
    Subsingleton (derivedStemTower C s₀ t₀).lim := by
  let incl : InverseTower.Hom (derivedStemTower C s₀ t₀) (stemTower C s₀ t₀) :=
    { level := fun r => (LinearMap.range (C.i (s₀ + r) (t₀ + r))).subtype
      comm := fun r x => by
        change C.i (s₀ + r) (t₀ + r) (C.dCast (by omega) (by omega) x.1) =
          C.i (s₀ + r) (t₀ + r) (((C.derivedIter 1).dCast (by omega) (by omega) x).1)
        exact congrArg (C.i (s₀ + r) (t₀ + r))
          (derivedD_dCast_val (a := s₀ + (r + 1 : ℕ)) (b := t₀ + (r + 1 : ℕ))
            (c := s₀ + r + 1) (d := t₀ + r + 1) (by omega) (by omega) x).symm }
  refine ⟨fun a b => ?_⟩
  have hinj : Function.Injective incl.onLim := fun x y hxy => by
    apply Subtype.ext; funext n; exact Subtype.ext (congrFun (congrArg Subtype.val hxy) n)
  exact hinj (Subsingleton.elim (incl.onLim a) (incl.onLim b))

private lemma finite_of_finite_ker_of_finite_codomain {M N : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hker : Finite (LinearMap.ker f)) (hN : Finite N) : Finite M := by
  let sec : LinearMap.range f → M := fun y => Classical.choose y.2
  have hsec : ∀ y : LinearMap.range f, f (sec y) = y.1 := fun y => Classical.choose_spec y.2
  refine Finite.of_injective (fun x : M =>
    ((⟨x - sec ⟨f x, ⟨x, rfl⟩⟩, by rw [LinearMap.mem_ker, map_sub, hsec, sub_self]⟩ :
      LinearMap.ker f), f x)) ?_
  intro x₁ x₂ h
  have hfx : f x₁ = f x₂ := congrArg Prod.snd h
  have hk : x₁ - sec ⟨f x₁, ⟨x₁, rfl⟩⟩ = x₂ - sec ⟨f x₂, ⟨x₂, rfl⟩⟩ :=
    congrArg (fun p => p.1.1) h
  have hsec_eq : sec ⟨f x₁, ⟨x₁, rfl⟩⟩ = sec ⟨f x₂, ⟨x₂, rfl⟩⟩ := by
    congr 1; exact Subtype.ext hfx
  rw [hsec_eq] at hk; exact sub_left_inj.mp hk

lemma kernelTower_derivedStemTower_finite (C : BigradedExactCouple.{u, v} R 0) (s₀ t₀ : ℤ)
    (hfin : ∀ u v, Finite (C.pageE 2 u v)) :
    ∀ r, Finite ((InverseTower.kernelTower (derivedStemTower C s₀ t₀)).obj r) := by
  intro r
  induction r with
  | zero =>
    have : Subsingleton ((InverseTower.kernelTower (derivedStemTower C s₀ t₀)).obj 0) :=
      ⟨fun a b => Subtype.ext (by
        have ha : a.1 = 0 := a.2; have hb : b.1 = 0 := b.2; rw [ha, hb])⟩
    exact Finite.of_subsingleton
  | succ r ih =>
    have hker_map : Finite (LinearMap.ker ((derivedStemTower C s₀ t₀).map r)) := by
      have hker_i : Finite (LinearMap.ker ((C.derivedIter 1).i (s₀ + r) (t₀ + r))) := by
        rw [← (C.derivedIter 1).exact_ki (s₀ + r) (t₀ + r)]
        have : Finite ((C.derivedIter 1).E (s₀ + r) (t₀ + r + 1)) := hfin (s₀ + r) (t₀ + r + 1)
        exact Finite.of_surjective ((C.derivedIter 1).k (s₀ + r) (t₀ + r + 1)).rangeRestrict
          fun ⟨_, e, he⟩ => ⟨e, Subtype.ext he⟩
      let e : LinearMap.ker ((derivedStemTower C s₀ t₀).map r) ≃
          LinearMap.ker ((C.derivedIter 1).i (s₀ + r) (t₀ + r)) :=
        { toFun := fun x => ⟨(C.derivedIter 1).dCast (by omega) (by omega) x.1, x.2⟩
          invFun := fun y => ⟨(C.derivedIter 1).dCast (by omega) (by omega) y.1, by
            change (C.derivedIter 1).i _ _ ((C.derivedIter 1).dCast _ _
              ((C.derivedIter 1).dCast _ _ y.1)) = 0
            rw [dCast_dCast, dCast_self]; exact y.2⟩
          left_inv := fun x => Subtype.ext (by
            let x₁ : (C.derivedIter 1).D (s₀ + (r + 1 : ℕ)) (t₀ + (r + 1 : ℕ)) := x.1
            change (C.derivedIter 1).dCast _ _ ((C.derivedIter 1).dCast _ _ x₁) = x₁
            rw [dCast_dCast, dCast_self])
          right_inv := fun y => Subtype.ext (by
            change (C.derivedIter 1).dCast _ _ ((C.derivedIter 1).dCast _ _ y.1) = y.1
            rw [dCast_dCast, dCast_self]) }
      exact Finite.of_equiv _ e.symm
    refine finite_of_finite_ker_of_finite_codomain
      ((InverseTower.kernelTower (derivedStemTower C s₀ t₀)).map r) ?_ ih
    refine Finite.of_injective (fun x =>
      (⟨(x.1 : LinearMap.ker ((derivedStemTower C s₀ t₀).mapToZero (r + 1))).1,
        by
          have hx0 : ((InverseTower.kernelTower (derivedStemTower C s₀ t₀)).map r) x.1 = 0 := x.2
          exact congrArg Subtype.val hx0⟩ :
        LinearMap.ker ((derivedStemTower C s₀ t₀).map r))) ?_
    intro a b hab
    have h1 : a.1.1 = b.1.1 :=
      congrArg (fun p : LinearMap.ker ((derivedStemTower C s₀ t₀).map r) => p.1) hab
    exact Subtype.ext (Subtype.ext h1)

lemma iInf_range_iIter_eq_bot_of_finite_E2 (C : BigradedExactCouple.{u, v} R 0) (s₀ t₀ : ℤ)
    (hlim : Subsingleton (stemTower C s₀ t₀).lim)
    (hfin : ∀ u v, Finite (C.pageE 2 u v)) :
    ⨅ r : ℕ, LinearMap.range (C.iIter r s₀ t₀) = ⊥ := by
  have hlimD2 := lim_derivedStemTower_subsingleton C s₀ t₀ hlim
  have hlim1K := (InverseTower.kernelTower (derivedStemTower C s₀ t₀)).lim1_eq_zero_of_finite
    (kernelTower_derivedStemTower_finite C s₀ t₀ hfin)
  have hinf2 := InverseTower.iInf_range_mapToZero_eq_bot (derivedStemTower C s₀ t₀) hlimD2 hlim1K
  have hmap_val : ∀ r (y : (derivedStemTower C s₀ t₀).obj r),
      ((derivedStemTower C s₀ t₀).mapToZero r y).1 =
        C.dCast (s₁ := s₀) (t₁ := t₀) (s₂ := s₀ + (0 : ℕ)) (t₂ := t₀ + (0 : ℕ))
          (by omega) (by omega) (C.iIter r s₀ t₀ y.1) := by
    intro r
    induction r with
    | zero =>
      intro y
      let y' : C.D (s₀ + (0 : ℕ)) (t₀ + (0 : ℕ)) := y.1
      change y' = C.dCast (s₁ := s₀) (t₁ := t₀) (s₂ := s₀ + (0 : ℕ)) (t₂ := t₀ + (0 : ℕ))
        (by omega) (by omega) (C.dCast (by omega) (by omega) y')
      rw [dCast_dCast, dCast_self]
    | succ r ih =>
      intro y
      rw [InverseTower.mapToZero_succ, ih]
      let y' : (C.derivedIter 1).D (s₀ + (r + 1 : ℕ)) (t₀ + (r + 1 : ℕ)) := y
      change C.dCast (s₁ := s₀) (t₁ := t₀) (s₂ := s₀ + (0 : ℕ)) (t₂ := t₀ + (0 : ℕ))
        (by omega) (by omega)
        (C.iIter r s₀ t₀ (C.i (s₀ + r) (t₀ + r)
          (((C.derivedIter 1).dCast (by omega) (by omega) y').1))) =
        C.dCast (s₁ := s₀) (t₁ := t₀) (s₂ := s₀ + (0 : ℕ)) (t₂ := t₀ + (0 : ℕ))
          (by omega) (by omega) (C.iIter (r + 1) s₀ t₀ y'.1)
      rw [derivedD_dCast_val]
      exact congrArg (C.dCast (s₁ := s₀) (t₁ := t₀) (s₂ := s₀ + (0 : ℕ)) (t₂ := t₀ + (0 : ℕ))
        (by omega) (by omega)) (C.iIter_succ_right r s₀ t₀ y'.1).symm
  ext x
  simp only [Submodule.mem_iInf, Submodule.mem_bot]
  refine ⟨fun hx => ?_, fun h => by subst h; exact fun _ => Submodule.zero_mem _⟩
  have hx1 : x ∈ LinearMap.range (C.i s₀ t₀) := by
    rcases hx 1 with ⟨w, hw⟩; rw [C.iIter_succ_left] at hw; exact ⟨_, hw⟩
  let x₂ : (derivedStemTower C s₀ t₀).obj 0 :=
    (C.derivedIter 1).dCast (by omega) (by omega) ⟨x, hx1⟩
  have hx₂_mem : x₂ ∈ ⨅ r : ℕ, LinearMap.range ((derivedStemTower C s₀ t₀).mapToZero r) := by
    rw [Submodule.mem_iInf]; intro r
    rcases hx (r + 1) with ⟨w, hw⟩; rw [C.iIter_succ_right] at hw
    let y : (derivedStemTower C s₀ t₀).obj r :=
      ⟨C.i (s₀ + r) (t₀ + r) (C.dCast (by omega) (by omega) w), ⟨_, rfl⟩⟩
    refine ⟨y, Subtype.ext ?_⟩
    have h1 := hmap_val r y
    have h2 : x₂.1 = C.dCast (s₁ := s₀) (t₁ := t₀) (s₂ := s₀ + (0 : ℕ)) (t₂ := t₀ + (0 : ℕ))
        (by omega) (by omega) x :=
      derivedD_dCast_val (a := s₀) (b := t₀) (c := s₀ + (0 : ℕ)) (d := t₀ + (0 : ℕ))
        (by omega) (by omega) ⟨x, hx1⟩
    rw [h1, h2, hw]
  rw [hinf2, Submodule.mem_bot] at hx₂_mem
  have hx0 : C.dCast (s₁ := s₀) (t₁ := t₀) (s₂ := s₀ + (0 : ℕ)) (t₂ := t₀ + (0 : ℕ))
      (by omega) (by omega) x = 0 := by
    have h1 : x₂.1 = 0 := congrArg Subtype.val hx₂_mem
    rwa [derivedD_dCast_val (a := s₀) (b := t₀) (c := s₀ + (0 : ℕ)) (d := t₀ + (0 : ℕ))
      (by omega) (by omega) ⟨x, hx1⟩] at h1
  exact (C.dCast (s₁ := s₀) (t₁ := t₀) (s₂ := s₀ + (0 : ℕ)) (t₂ := t₀ + (0 : ℕ))
    (by omega) (by omega)).injective (by simpa using hx0)

/-- **Boardman–Adams Strong Convergence (Associated Graded Isomorphism):**
For any half-plane exact couple with `lim_r D (s + 1 + r) (n + s + r) = 0` and finite `E₂`-page,
`F^s A_n / F^{s+1} A_n ≃ₗ[R] E_∞ s (n + s)`. -/
def strong_convergence_filtration_equiv_EInfty (C : BigradedExactCouple.{u, v} R 0)
    (hHP : IsHalfPlane C) (n : ℤ) (s : ℕ)
    (hlim : Subsingleton (stemTower C (s + 1) (n + s)).lim)
    (hfin : ∀ u v, Finite (C.pageE 2 u v)) :
    filtrationGraded C n s ≃ₗ[R] pageEInfty C s (n + s) :=
  LinearEquiv.ofBijective (filtrationToEInfty C n s)
    ⟨filtrationToEInfty_injective C hHP n s,
     filtrationToEInfty_surjective_of_iInf_range_eq_bot C n s
       (iInf_range_iIter_eq_bot_of_finite_E2 C (s + 1) (n + s) hlim hfin)⟩

/-- **Finite-Type Stabilization (`E_∞ ≃ₗ E_r`):**
For any half-plane exact couple and bidegree `(s, t)` (`s : ℕ`) with finite `E₂ s t`,
`E_∞ s t ≃ₗ[R] E_r s t` for all sufficiently large `r`. -/
theorem pageEInfty_equiv_pageE_of_finite_E2 (C : BigradedExactCouple.{u, v} R 0)
    (hHP : IsHalfPlane C) (s : ℕ) (t : ℤ) (hfin : Finite (C.pageE 2 s t)) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r ≥ r₀, Nonempty (pageEInfty C s t ≃ₗ[R] C.pageE r s t) := by
  classical
  have hfinQ : Finite (C.subquot 1 s t) := Finite.of_equiv _ (C.pageE_equiv_subquot 2 s t).toEquiv
  have : Fintype (C.subquot 1 s t) := Fintype.ofFinite _
  let qMap : C.cycles 1 s t →ₗ[R] C.subquot 1 s t := Submodule.mkQ _
  let img : ℕ → Submodule R (C.subquot 1 s t) := fun k =>
    Submodule.map qMap (Submodule.comap (C.cycles 1 s t).subtype (C.cycles (k + 1) s t))
  let c : ℕ → ℕ := fun k => (img k : Set (C.subquot 1 s t)).toFinset.card
  obtain ⟨cmin, hcmin⟩ := WellFounded.has_min Nat.lt_wfRel.wf (Set.range c) ⟨c 0, 0, rfl⟩
  rcases hcmin.1 with ⟨k₀, hk₀⟩
  have hZ_stab : ∀ m ≥ k₀ + 1, C.cycles m s t = C.cycles (k₀ + 1) s t := by
    intro m hm
    refine le_antisymm (C.cycles_antitone s t hm) ?_
    have hle : img (m - 1) ≤ img k₀ := Submodule.map_mono (Submodule.comap_mono
      (C.cycles_antitone s t (by omega)))
    have hcard : c k₀ ≤ c (m - 1) := by
      by_contra hlt
      have hlt' : c (m - 1) < c k₀ := Nat.lt_of_not_ge hlt
      rw [hk₀] at hlt'; exact hcmin.2 (c (m - 1)) ⟨m - 1, rfl⟩ hlt'
    have himg : img (m - 1) = img k₀ := by
      have hfeq := Finset.eq_of_subset_of_card_le
        (fun x hx => Set.mem_toFinset.mpr (hle (Set.mem_toFinset.mp hx))) hcard
      ext x; simpa using Finset.ext_iff.mp hfeq x
    intro e he
    have he1 : e ∈ C.cycles 1 s t := C.cycles_antitone s t (by omega) he
    have hmem : qMap ⟨e, he1⟩ ∈ img (m - 1) := by rw [himg]; exact ⟨⟨e, he1⟩, he, rfl⟩
    rcases hmem with ⟨⟨e', he'1⟩, he'm, hq⟩
    have hq' : Submodule.Quotient.mk ⟨e', he'1⟩ =
        (Submodule.Quotient.mk ⟨e, he1⟩ : C.subquot 1 s t) := hq
    rw [Submodule.Quotient.eq] at hq'
    have he'm' : e' ∈ C.cycles m s t := by
      have hm1 : m - 1 + 1 = m := by omega
      change e' ∈ C.cycles (m - 1 + 1) s t at he'm; rwa [hm1] at he'm
    simpa using Submodule.sub_mem _ he'm' (C.boundaries_le_cycles 1 m s t hq')
  refine ⟨max (k₀ + 1) s + 1, by omega, fun r hr => ?_⟩
  have hZeq : cyclesInfty C s t = C.cycles (r - 1) s t := by
    refine le_antisymm (iInf_le _ _) (le_iInf fun m => ?_)
    rcases le_total m (k₀ + 1) with h | h
    · exact le_trans (C.cycles_antitone s t (by omega)) (C.cycles_antitone s t h)
    · rw [hZ_stab m h, hZ_stab (r - 1) (by omega)]
  have hBeq : boundariesInfty C s t = C.boundaries (r - 1) s t := by
    rw [hHP.boundariesInfty_eq s t, (hHP.boundaries_eq_of_ge s t (m := r - 1) (by omega)).symm]
  refine ⟨(Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hZeq) ?_).trans
    (C.pageE_equiv_subquot r s t).symm⟩
  ext ⟨e, he⟩; simp [hBeq]

/-! ### Vanishing-Line Collapse and Finite Cardinality Product Formula -/

/-- If `cycles` and `boundaries` stabilize at `m = 1` (`E₂`-page), then `E_∞ s t ≃ₗ[R] E_2 s t`. -/
def pageEInfty_equiv_pageE2_of_collapse (C : BigradedExactCouple.{u, v} R 0) (s t : ℤ)
    (hZ : ∀ m ≥ 1, C.cycles m s t = C.cycles 1 s t)
    (hB : ∀ m ≥ 1, C.boundaries m s t = C.boundaries 1 s t) :
    pageEInfty C s t ≃ₗ[R] C.pageE 2 s t := by
  have hZeq : cyclesInfty C s t = C.cycles 1 s t := by
    refine le_antisymm (iInf_le _ 1) (le_iInf fun m => ?_)
    cases m with
    | zero => rw [C.cycles_zero]; exact le_top
    | succ m => rw [hZ (m + 1) (by omega)]
  have hBeq : boundariesInfty C s t = C.boundaries 1 s t := by
    refine le_antisymm (iSup_le fun m => ?_) (le_iSup (fun m => C.boundaries m s t) 1)
    cases m with
    | zero => rw [C.boundaries_zero]; exact bot_le
    | succ m => rw [hB (m + 1) (by omega)]
  refine (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hZeq) ?_).trans
    (C.pageE_equiv_subquot 2 s t).symm
  ext ⟨e, he⟩; simp [hBeq]

private lemma natCard_eq_mul_quotient {M : Type v} [AddCommGroup M] [Module R M]
    (P : Submodule R M) : Nat.card M = Nat.card (M ⧸ P) * Nat.card P := by
  let sec : (M ⧸ P) → M := fun q => Classical.choose (Submodule.mkQ_surjective P q)
  have hsec : ∀ q, Submodule.mkQ P (sec q) = q :=
    fun q => Classical.choose_spec (Submodule.mkQ_surjective P q)
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun x => (Submodule.mkQ P x,
        ⟨x - sec (Submodule.mkQ P x), by
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hsec, sub_self]⟩)
      invFun := fun p => sec p.1 + p.2.1
      left_inv := fun x => add_sub_cancel _ _
      right_inv := fun ⟨q, ⟨p, hp⟩⟩ => by
        have hq : Submodule.mkQ P (sec q + p) = q := by
          rw [map_add, hsec, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr hp, add_zero]
        refine Prod.ext hq (Subtype.ext ?_)
        dsimp only; rw [hq, add_sub_cancel_left] }

/-- Cardinality product formula along a finite descending filtration (`F^{s₀} A_n = ⊥`):
`|A_n| = ∏_{s < s₀} |F^s A_n / F^{s+1} A_n|`. -/
theorem natCard_D0_eq_prod_filtrationGraded (C : BigradedExactCouple.{u, v} R 0) (n : ℤ) (s₀ : ℕ)
    (hbot : filtration C n s₀ = ⊥) :
    Nat.card (C.D 0 n) = ∏ s ∈ Finset.range s₀, Nat.card (filtrationGraded C n s) := by
  have hstep : ∀ k, Nat.card (C.D 0 n) =
      (∏ s ∈ Finset.range k, Nat.card (filtrationGraded C n s)) * Nat.card (filtration C n k) := by
    intro k
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, one_mul]
      exact Nat.card_congr (LinearEquiv.ofTop _ (filtration_zero C n)).symm.toEquiv
    | succ k ih =>
      rw [ih, Finset.prod_range_succ, mul_assoc]; congr 1
      let P := Submodule.comap (filtration C n k).subtype (filtration C n (k + 1))
      rw [natCard_eq_mul_quotient P]; congr 1
      exact Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, filtration_antitone C n (Nat.le_succ k) y.2⟩, y.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [hstep s₀]
  have h1 : Nat.card (filtration C n s₀) = 1 := by rw [hbot]; exact Nat.card_unique
  rw [h1, mul_one]

/-- Combined convergence and cardinality product formula:
`|A_n| = ∏_{s < s₀} |E_∞^{s, n+s}|` when `F^{s₀} A_n = ⊥` and the spectral sequence converges. -/
theorem natCard_D0_eq_prod_pageEInfty (C : BigradedExactCouple.{u, v} R 0)
    (hHP : IsHalfPlane C) (n : ℤ) (s₀ : ℕ) (hbot : filtration C n s₀ = ⊥)
    (hlim : ∀ s < s₀, Subsingleton (stemTower C (s + 1) (n + s)).lim)
    (hfin : ∀ u v, Finite (C.pageE 2 u v)) :
    Nat.card (C.D 0 n) = ∏ s ∈ Finset.range s₀, Nat.card (pageEInfty C s (n + s)) := by
  rw [natCard_D0_eq_prod_filtrationGraded C n s₀ hbot]
  exact Finset.prod_congr rfl fun s hs => Nat.card_congr
    (strong_convergence_filtration_equiv_EInfty C hHP n s
      (hlim s (Finset.mem_range.mp hs)) hfin).toEquiv

end FiltrationAndEInfty

end SymmetryPhysics.Topology.GeometricBordism.TowerConvergence
