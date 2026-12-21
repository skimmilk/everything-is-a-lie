/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Foundations.Translators.CertifiedTrilinearSingletRefinement

/-!
# Certified Brauer–Klimyk Decomposition and Quartic Singlet Refinement Engine

Builds a certified executable Brauer–Klimyk tensor-product decomposer (`certifiedBrauerKlimyk`)
and quartic singlet multiplicity engine (`certifiedQuarticSingletMult`) on top of the certified
Freudenthal, dominant-chamber reflection, and opposition-dual core:

1. **Executable Engine (`certifiedBrauerKlimyk`, `certifiedQuarticSingletMult`)**: decomposes
   `V_{l1} ⊗ V_{l2}` and `V_{l3} ⊗ V_{l4}` into duplicate-free dominant character polynomials and
   contracts dual irreducibles `∑_{(ν, m₁₂)} m₁₂ · m₃₄(ν*)` via `dualWeightCert`.
2. **Exact Refinement Theorems (`certifiedBrauerKlimyk_eq_tensor_decomp`,
   `certifiedQuarticSingletMult_eq_true_mult`)**: proved for any finite-dimensional split semisimple
   `[LieAlgebra.IsKilling K L]` Lie algebra carrying a `RootSysModel b R` and
   `CertifiedPosRoots M posRoots`, certifying exact equality `m = (c₄ 0 : ℤ)` against Mathlib's
   `SimpleHighestWeight` tensor-product formal characters.
3. **Concrete Non-Vacuity on `sl₂(ℂ)` (`sl2_quartic_singlet_concrete_nonvacuity`)**: instantiates
   `certifiedQuarticSingletMult_eq_true_mult` on `SpecialLinear.sl (Fin 2) ℂ` for `2⊗2⊗2⊗2 = 2`,
   `3⊗3⊗2⊗2 = 2`, `4⊗2⊗2⊗2 = 1`, and `2⊗2⊗2⊗3 = 0`.
4. **Multi-Algebra Kernel-Verified Quartic Suite (`certified_quartic_singlet_suite`)**: verifies
   quartic singlet multiplicities via kernel `decide` across `SU(2)`, `SU(3)`, `SU(4)`, `SU(5)`,
   `Sp(2)`, `G₂`, `SO(7)`, and `SO(10)`.
-/

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

/-! ### 1. Certified Brauer–Klimyk Decomposition and Quartic Singlet Engine -/

/-- Looks up the coefficient of weight `w` in a character polynomial `ch` (`0` if absent). -/
def lookupCoeff (ch : CharPoly) (w : Wt) : Int :=
  match ch.find? (fun p => p.1 == w) with | some (_, m) => m | none => 0

/-- Adds `delta` to the coefficient of `w` in a duplicate-free character polynomial, dropping
entries whose coefficient cancels to `0`. -/
def addCoeff : CharPoly → Wt → Int → CharPoly
  | [], w, d => if d == 0 then [] else [(w, d)]
  | (w', m) :: rest, w, d =>
    if w' == w then let m' := m + d; if m' == 0 then rest else (w', m') :: rest
    else (w', m) :: addCoeff rest w d

/-- Certified Brauer–Klimyk fold accumulating reflected dominant weights into a `CharPoly`. -/
def brauerKlimykFoldCert (R : RootSys) (fuel : Nat) (mu rho : Wt) :
    CharPoly → CharPoly → Option CharPoly
  | [], acc => some acc
  | (γ, m) :: rest, acc =>
    match reflectDomStrictCert R.cartan fuel (vecAdd (vecAdd mu γ) rho) [] with
    | .outOfFuel => none
    | .wall _ _ => brauerKlimykFoldCert R fuel mu rho rest acc
    | .dom W xDom =>
      brauerKlimykFoldCert R fuel mu rho rest (addCoeff acc (vecSub xDom rho) ((-1 : Int) ^ W.length * m))

/-- Certified Brauer–Klimyk decomposition of `V_lam ⊗ V_mu` into a duplicate-free dominant
`CharPoly`, selecting the smaller-dimension leg for Freudenthal weight expansion. -/
def certifiedBrauerKlimyk (R : RootSys) (posRoots : List PosRoot) (lam mu : Wt) : Option CharPoly :=
  let (a, b) := if weylDimWith R posRoots lam ≤ weylDimWith R posRoots mu then (lam, mu) else (mu, lam)
  match freudenthalCharCert R posRoots a with
  | none => none
  | some ch => brauerKlimykFoldCert R (posRoots.length + 1) b (List.replicate R.rank 1) ch []

/-- Certified quartic contraction fold summing `m₁₂ * lookupCoeff c34 ν*` over `(ν, m₁₂) ∈ c12`. -/
def quarticFoldCert (R : RootSys) (posRoots : List PosRoot) (c34 : CharPoly) :
    CharPoly → Int → Option Int
  | [], acc => some acc
  | (nu, m12) :: rest, acc =>
    match dualWeightCert R posRoots nu with
    | none => none
    | some nuDual => quarticFoldCert R posRoots c34 rest (acc + m12 * lookupCoeff c34 nuDual)

/-- Certified quartic singlet multiplicity `mult(1, V_{l1} ⊗ V_{l2} ⊗ V_{l3} ⊗ V_{l4})` obtained by
contracting certified Brauer–Klimyk decompositions of `V_{l1} ⊗ V_{l2}` and `V_{l3} ⊗ V_{l4}`
through certified opposition duals `dualWeightCert`. -/
def certifiedQuarticSingletMult (R : RootSys) (posRoots : List PosRoot) (l1 l2 l3 l4 : Wt) : Option Int :=
  match certifiedBrauerKlimyk R posRoots l1 l2, certifiedBrauerKlimyk R posRoots l3 l4 with
  | some c12, some c34 => quarticFoldCert R posRoots c34 c12 0
  | _, _ => none

private lemma lookupCoeff_nil (w : Wt) : lookupCoeff [] w = 0 := rfl

private lemma lookupCoeff_cons (w' : Wt) (m : Int) (rest : CharPoly) (w : Wt) :
    lookupCoeff ((w', m) :: rest) w = if w' == w then m else lookupCoeff rest w := by
  unfold lookupCoeff; simp only [List.find?_cons]; cases w' == w <;> rfl

private lemma lookupCoeff_eq_zero_of_not_mem {ch : CharPoly} {w : Wt} (h : w ∉ ch.map Prod.fst) :
    lookupCoeff ch w = 0 := by
  induction ch with
  | nil => rfl
  | cons p rest ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [lookupCoeff_cons, beq_eq_false_iff_ne.mpr (Ne.symm h.1)]; exact ih h.2

private lemma lookupCoeff_mem_of_nodup {ch : CharPoly} (hnd : (ch.map Prod.fst).Nodup)
    {p : Wt × Int} (hp : p ∈ ch) : lookupCoeff ch p.1 = p.2 := by
  induction ch with
  | nil => cases hp
  | cons q rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [lookupCoeff_cons]; simp
    · have hne : q.1 ≠ p.1 := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨p, hp', rfl⟩)
      rw [lookupCoeff_cons, beq_eq_false_iff_ne.mpr hne]; exact ih hnd.2 hp'

private lemma mem_of_lookupCoeff_ne_zero {ch : CharPoly} {w : Wt} (h : lookupCoeff ch w ≠ 0) : (w, lookupCoeff ch w) ∈ ch := by
  induction ch with
  | nil => exact absurd rfl h
  | cons p rest ih =>
    rw [lookupCoeff_cons] at h ⊢
    cases hbw : p.1 == w
    · simp only [hbw, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact List.mem_cons_of_mem p (ih h)
    · have heq : p.1 = w := beq_iff_eq.mp hbw; rcases p with ⟨pw, pm⟩; dsimp only at heq; subst heq; simp

private lemma addCoeff_spec {ch : CharPoly} (hnd : (ch.map Prod.fst).Nodup) (hnz : ∀ p ∈ ch, p.2 ≠ 0) (w : Wt) (d : Int) :
    ((addCoeff ch w d).map Prod.fst).Nodup ∧ (∀ p ∈ addCoeff ch w d, p.2 ≠ 0) ∧
    (∀ p ∈ addCoeff ch w d, p.1 = w ∨ p.1 ∈ ch.map Prod.fst) ∧
    (∀ u : Wt, lookupCoeff (addCoeff ch w d) u = lookupCoeff ch u + if u = w then d else 0) := by
  induction ch with
  | nil =>
    unfold addCoeff; split_ifs with hd
    · have hd0 : d = 0 := beq_iff_eq.mp hd
      exact ⟨List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h), fun u => by simp [lookupCoeff_nil, hd0]⟩
    · have hd0 : d ≠ 0 := by simpa using hd
      refine ⟨by simp, (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact hd0),
        (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact Or.inl rfl), fun u => ?_⟩
      rw [lookupCoeff_cons, lookupCoeff_nil, zero_add]; by_cases hu : u = w
      · subst hu; simp
      · simp [beq_eq_false_iff_ne.mpr (Ne.symm hu), hu]
  | cons p rest ih =>
    rcases p with ⟨w', m⟩; rw [List.map_cons, List.nodup_cons] at hnd
    have hnz_m : m ≠ 0 := hnz (w', m) List.mem_cons_self
    have hnz_r : ∀ q ∈ rest, q.2 ≠ 0 := fun q hq => hnz q (List.mem_cons_of_mem _ hq)
    unfold addCoeff; by_cases hww : w' = w
    · subst hww; simp only [beq_self_eq_true, ↓reduceIte]; split_ifs with hsum
      · have hmd : m + d = 0 := beq_iff_eq.mp hsum
        refine ⟨hnd.2, hnz_r, fun q hq => Or.inr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, hq, rfl⟩)), fun u => ?_⟩
        rw [lookupCoeff_cons]; by_cases hu : u = w'
        · subst hu; simp only [beq_self_eq_true, ↓reduceIte, lookupCoeff_eq_zero_of_not_mem hnd.1]; omega
        · simp [beq_eq_false_iff_ne.mpr (Ne.symm hu), hu]
      · have hmd : m + d ≠ 0 := by simpa using hsum
        refine ⟨by simp [hnd.1, hnd.2], fun q hq => (List.mem_cons.mp hq).elim (fun h => by subst h; exact hmd) (hnz_r q),
          fun q hq => (List.mem_cons.mp hq).elim (fun h => by subst h; exact Or.inl rfl)
            (fun h => Or.inr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, h, rfl⟩))), fun u => ?_⟩
        rw [lookupCoeff_cons, lookupCoeff_cons]; by_cases hu : u = w'
        · subst hu; simp
        · simp [beq_eq_false_iff_ne.mpr (Ne.symm hu), hu]
    · simp only [beq_eq_false_iff_ne.mpr hww, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ih_nd, ih_nz, ih_sub, ih_lu⟩ := ih hnd.2 hnz_r
      have hw'_not : w' ∉ (addCoeff rest w d).map Prod.fst := fun hmem => by
        obtain ⟨q, hq, hqw⟩ := List.mem_map.mp hmem
        exact (ih_sub q hq).elim (fun h1 => hww (hqw.symm.trans h1)) (fun h2 => hnd.1 (hqw ▸ h2))
      refine ⟨by simp [hw'_not, ih_nd], fun q hq => (List.mem_cons.mp hq).elim (fun h => by subst h; exact hnz_m) (ih_nz q),
        fun q hq => (List.mem_cons.mp hq).elim (fun h => by subst h; exact Or.inr List.mem_cons_self)
          (fun h => (ih_sub q h).imp id (List.mem_cons_of_mem _)), fun u => ?_⟩
      rw [lookupCoeff_cons, lookupCoeff_cons]; by_cases huw' : u = w'
      · subst huw'; simp [hww]
      · simp [beq_eq_false_iff_ne.mpr (Ne.symm huw'), ih_lu u]

private lemma brauerKlimykFoldCert_spec {R : RootSys} {fuel : Nat} {mu rho : Wt} :
    ∀ {ch acc out : CharPoly}, (acc.map Prod.fst).Nodup → (∀ p ∈ acc, p.2 ≠ 0) →
      brauerKlimykFoldCert R fuel mu rho ch acc = some out →
      (out.map Prod.fst).Nodup ∧ (∀ p ∈ out, p.2 ≠ 0) ∧
      (∀ p ∈ out, p.1 ∈ acc.map Prod.fst ∨
        ∃ q ∈ ch, ∃ W xDom, reflectDomStrictCert R.cartan fuel (vecAdd (vecAdd mu q.1) rho) [] = .dom W xDom ∧
          p.1 = vecSub xDom rho) ∧
      (∀ q ∈ ch, reflectDomStrictCert R.cartan fuel (vecAdd (vecAdd mu q.1) rho) [] ≠ .outOfFuel) ∧
      (∀ u : Wt, lookupCoeff out u = lookupCoeff acc u + (ch.map fun q =>
        match reflectDomStrictCert R.cartan fuel (vecAdd (vecAdd mu q.1) rho) [] with
        | .dom W xDom => if vecSub xDom rho = u then (-1 : Int) ^ W.length * q.2 else 0 | _ => 0).sum)
  | [], acc, out, hnd, hnz, h => by
    cases h; exact ⟨hnd, hnz, (fun p hp => Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩)), (fun _ hq => by cases hq), fun _ => by simp⟩
  | (γ, m) :: rest, acc, out, hnd, hnz, h => by
    dsimp [brauerKlimykFoldCert] at h
    cases hr : reflectDomStrictCert R.cartan fuel (vecAdd (vecAdd mu γ) rho) [] <;> rw [hr] at h <;> dsimp only at h
    · obtain ⟨h1, h2, h3, h4, h5⟩ := brauerKlimykFoldCert_spec hnd hnz h
      refine ⟨h1, h2, fun p hp => (h3 p hp).imp id (fun ⟨q, hq, ex⟩ => ⟨q, List.mem_cons_of_mem _ hq, ex⟩),
        fun q hq => (List.mem_cons.mp hq).elim (fun hq' => by subst hq'; simp [hr]) (h4 q), fun u => by simp [h5 u, hr]⟩
    · rename_i W xDom
      obtain ⟨hnd', hnz', hsub', hlu'⟩ := addCoeff_spec hnd hnz (vecSub xDom rho) ((-1 : Int) ^ W.length * m)
      obtain ⟨h1, h2, h3, h4, h5⟩ := brauerKlimykFoldCert_spec hnd' hnz' h
      refine ⟨h1, h2, fun p hp => ?_,
        fun q hq => (List.mem_cons.mp hq).elim (fun hq' => by subst hq'; simp [hr]) (h4 q), fun u => ?_⟩
      · rcases h3 p hp with hpAcc | ⟨q, hq, ex⟩
        · obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hpAcc
          rcases hsub' q hq with hqEq | hqOld
          · exact Or.inr ⟨(γ, m), List.mem_cons_self, W, xDom, hr, hqp.symm.trans hqEq⟩
          · exact Or.inl (hqp ▸ hqOld)
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, ex⟩
      · rw [h5 u, hlu' u, List.map_cons, List.sum_cons, hr]; dsimp only
        by_cases hEq : u = vecSub xDom rho
        · rw [if_pos hEq, if_pos hEq.symm]; omega
        · rw [if_neg hEq, if_neg (Ne.symm hEq)]; omega
    · cases h

private lemma quarticFoldCert_spec {R : RootSys} {posRoots : List PosRoot} {c34 : CharPoly} :
    ∀ {c12 : CharPoly} {acc out : Int}, quarticFoldCert R posRoots c34 c12 acc = some out →
      (∀ p ∈ c12, ∃ nuDual, dualWeightCert R posRoots p.1 = some nuDual) ∧
      out = acc + (c12.map fun p => match dualWeightCert R posRoots p.1 with
        | some nuDual => p.2 * lookupCoeff c34 nuDual | none => 0).sum
  | [], acc, out, h => by cases h; exact ⟨(fun _ hp => by cases hp), by simp⟩
  | (nu, m12) :: rest, acc, out, h => by
    dsimp [quarticFoldCert] at h
    cases hd : dualWeightCert R posRoots nu with
    | none => rw [hd] at h; cases h
    | some nuDual =>
      rw [hd] at h; dsimp only at h
      obtain ⟨h1, h2⟩ := quarticFoldCert_spec h
      refine ⟨fun p hp => (List.mem_cons.mp hp).elim (fun hp' => by subst hp'; exact ⟨nuDual, hd⟩) (h1 p), ?_⟩
      simp only [List.map_cons, List.sum_cons, hd]; omega

/-! ### 2. Exact Refinement Theorems on Any Split Semisimple Lie Algebra -/

section QuarticRefinement
noncomputable section

open scoped TensorProduct BigOperators EverythingIsALie.Lie.WeylGroupWeightInvariance
open LieAlgebra LieAlgebra.IsKilling LieModule Module RootPairing
open EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.VermaModuleExistence
open EverythingIsALie.Lie.WeylDimension (weylRho)
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.ComplexWeylCharacterTheorem
open EverythingIsALie.Lie.CartanWeylExistence EverythingIsALie.Lie.SplitTriangularizability
open EverythingIsALie.Lie.BrauerKlimykTensorFormula

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] {b : (rootSystem H).Base} {R : RootSys}

private lemma exists_wt_of_isDominantIntegral (M : RootSysModel b R) {μ : Dual K H} (hμ : IsDominantIntegral b μ) :
    ∃ eta : Wt, eta.length = R.rank ∧ (∀ x ∈ eta, 0 ≤ x) ∧ wtOfDynkin M eta = μ := by
  let n : Fin R.rank → ℕ := fun i => (hμ (M.idxEquiv i).1 (M.idxEquiv i).2).choose
  let eta : Wt := List.ofFn fun i : Fin R.rank => (n i : Int)
  refine ⟨eta, by simp [eta], fun x hx => (List.mem_ofFn.mp hx).elim fun _ h => h ▸ Int.natCast_nonneg _,
    dual_ext_coroot' M fun i => ?_⟩
  have hspec : (rootSystem H).coroot' (M.idxEquiv i).1 μ = (n i : K) := (hμ (M.idxEquiv i).1 (M.idxEquiv i).2).choose_spec
  rw [wtOfDynkin_coroot' M eta i, hspec]; simp [eta, getInt, i.2]

private lemma dom_nonneg_of_wtOfDynkin_isDominantIntegral (M : RootSysModel b R) {x : Wt}
    (hx : x.length = R.rank) (hdom : IsDominantIntegral b (wtOfDynkin M x)) : ∀ z ∈ x, 0 ≤ z := by
  intro z hz; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
  have hjr : j < R.rank := by omega
  obtain ⟨n, hn⟩ := hdom (M.idxEquiv ⟨j, hjr⟩).1 (M.idxEquiv ⟨j, hjr⟩).2
  change (rootSystem H).coroot' (M.idxEquiv ⟨j, hjr⟩).1 (wtOfDynkin M x) = (n : K) at hn
  rw [wtOfDynkin_coroot' M x ⟨j, hjr⟩, getInt_eq_getElem hj] at hn
  have hEq : x[j] = (n : Int) := Int.cast_injective (α := K) (by simpa using hn); omega

private lemma vecSub_rho_eq_iff {r : Nat} {xDom eta : Wt} (hx : xDom.length = r) (he : eta.length = r) :
    vecSub xDom (List.replicate r 1) = eta ↔ xDom = vecAdd eta (List.replicate r 1) := by
  have hsub_len : (vecSub xDom (List.replicate r 1)).length = r := by simp [vecSub, hx]
  have hadd_len : (vecAdd eta (List.replicate r 1)).length = r := by simp [vecAdd, he]
  constructor
  · intro h; refine list_eq_of_getInt_eq hx hadd_len fun i => ?_
    have hi := congrArg (fun l => getInt l i.1) h
    rw [getInt_vecSub (by omega) (by simp [i.2]), getInt_replicate i.2] at hi
    rw [getInt_vecAdd (by omega) (by simp [i.2]), getInt_replicate i.2]; omega
  · intro h; refine list_eq_of_getInt_eq hsub_len he fun i => ?_
    have hi := congrArg (fun l => getInt l i.1) h
    rw [getInt_vecAdd (by omega) (by simp [i.2]), getInt_replicate i.2] at hi
    rw [getInt_vecSub (by omega) (by simp [i.2]), getInt_replicate i.2]; omega

private lemma racahSpeiserFoldCert_of_noFuel {R : RootSys} {fuel : Nat} {mu rho target : Wt} :
    ∀ {ch : CharPoly} (acc : Int),
      (∀ q ∈ ch, reflectDomStrictCert R.cartan fuel (vecAdd (vecAdd mu q.1) rho) [] ≠ .outOfFuel) →
      racahSpeiserFoldCert R fuel mu rho target ch acc = some (acc + (ch.map fun q =>
        match reflectDomStrictCert R.cartan fuel (vecAdd (vecAdd mu q.1) rho) [] with
        | .dom W xDom => if xDom == target then (-1 : Int) ^ W.length * q.2 else 0 | _ => 0).sum)
  | [], acc, _ => by simp [racahSpeiserFoldCert]
  | (γ, m) :: rest, acc, hno => by
    dsimp [racahSpeiserFoldCert]
    have hrest : ∀ q ∈ rest, reflectDomStrictCert R.cartan fuel (vecAdd (vecAdd mu q.1) rho) [] ≠ .outOfFuel :=
      fun q hq => hno q (List.mem_cons_of_mem _ hq)
    cases hr : reflectDomStrictCert R.cartan fuel (vecAdd (vecAdd mu γ) rho) [] with
    | outOfFuel => exact absurd hr (hno (γ, m) List.mem_cons_self)
    | wall W i => simp [racahSpeiserFoldCert_of_noFuel acc hrest, hr]
    | dom W xDom =>
      dsimp only; rw [racahSpeiserFoldCert_of_noFuel _ hrest]; simp only [List.map_cons, List.sum_cons, hr]
      congr 1; split_ifs <;> ring

private lemma certifiedBrauerKlimyk_ordered
    {M : RootSysModel b R} {posRoots : List PosRoot} (hpos : CertifiedPosRoots M posRoots)
    {a bWt : Wt} (ha_len : a.length = R.rank) (ha_dom : ∀ x ∈ a, 0 ≤ x)
    (hb_len : bWt.length = R.rank) (hb_dom : ∀ x ∈ bWt, 0 ≤ x)
    {c : Dual K H →₀ ℕ} (hc_dom : ∀ ν ∈ c.support, IsDominantIntegral b ν)
    (hdecomp :
      letI := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hb_len hb_dom)
      letI := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M ha_len ha_dom)
      formalChar H (SimpleHighestWeight b (wtOfDynkin M bWt) ⊗[K]
        SimpleHighestWeight b (wtOfDynkin M a)) = irredCharSum b c)
    {ch out : CharPoly} (hch : freudenthalCharCert R posRoots a = some ch)
    (hfold : brauerKlimykFoldCert R (posRoots.length + 1) bWt (List.replicate R.rank 1) ch [] = some out) :
    (out.map Prod.fst).Nodup ∧
    (∀ p ∈ out, p.1.length = R.rank ∧ (∀ x ∈ p.1, 0 ≤ x) ∧ 0 < p.2 ∧ p.2 = (c (wtOfDynkin M p.1) : ℤ)) ∧
    (∀ eta : Wt, eta.length = R.rank → (∀ x ∈ eta, 0 ≤ x) → lookupCoeff out eta = (c (wtOfDynkin M eta) : ℤ)) ∧
    (∀ ν ∈ c.support, ∃ p ∈ out, wtOfDynkin M p.1 = ν) := by
  obtain ⟨_, hsound, _⟩ := freudenthalCharCert_refines_formalChar hpos ha_len ha_dom hch
  obtain ⟨hnd, hnz, hdomSrc, hnoFuel, hlookup⟩ :=
    brauerKlimykFoldCert_spec (acc := []) List.nodup_nil (fun _ h => by cases h) hfold
  set rho := List.replicate R.rank (1 : Int); set fuel := posRoots.length + 1
  have hlu_eq : ∀ eta : Wt, eta.length = R.rank → (∀ x ∈ eta, 0 ≤ x) →
      lookupCoeff out eta = (c (wtOfDynkin M eta) : ℤ) := fun eta heta_len heta_dom => by
    have hrs : certifiedRacahSpeiserMult R posRoots a bWt eta = some (lookupCoeff out eta) := by
      unfold certifiedRacahSpeiserMult; rw [hch]; dsimp only
      rw [racahSpeiserFoldCert_of_noFuel (target := vecAdd eta rho) 0 hnoFuel, hlookup eta, lookupCoeff_nil]
      congr 1; congr 1; congr 1; refine List.map_congr_left fun q hq => ?_
      have hlen : (vecAdd (vecAdd bWt q.1) rho).length = R.rank := by simp [vecAdd, hb_len, (hsound q hq).1, rho]
      have href := reflectDomStrictCert_refines M (fuel := fuel) hlen
      cases hr : reflectDomStrictCert R.cartan fuel (vecAdd (vecAdd bWt q.1) rho) [] with
      | outOfFuel => exact absurd hr (hnoFuel q hq)
      | wall _ _ => rfl
      | dom W xDom =>
        rw [hr] at href; dsimp only
        have hiff : (xDom == vecAdd eta rho) = true ↔ vecSub xDom rho = eta := by
          rw [beq_iff_eq, vecSub_rho_eq_iff href.1 heta_len]
        by_cases htest : vecSub xDom rho = eta
        · rw [if_pos (hiff.mpr htest), if_pos htest]
        · rw [if_neg (fun h => htest (hiff.mp h)), if_neg htest]
    exact certifiedRacahSpeiserMult_eq_brauerKlimyk hpos ha_len ha_dom hb_len hb_dom
      heta_len heta_dom hc_dom hdecomp hrs
  have hout_spec : ∀ p ∈ out, p.1.length = R.rank ∧ (∀ x ∈ p.1, 0 ≤ x) ∧ 0 < p.2 ∧
      p.2 = (c (wtOfDynkin M p.1) : ℤ) := fun p hp => by
    rcases hdomSrc p hp with hnil | ⟨q, hq, W, xDom, hr, hp1⟩
    · cases hnil
    · have hlen : (vecAdd (vecAdd bWt q.1) rho).length = R.rank := by simp [vecAdd, hb_len, (hsound q hq).1, rho]
      have href := reflectDomStrictCert_refines M (fuel := fuel) hlen; rw [hr] at href
      obtain ⟨hxDom_len, _, hdom_wt, _⟩ := href
      have hp_len : p.1.length = R.rank := by rw [hp1]; simp [vecSub, hxDom_len, rho]
      have hp_dom : ∀ x ∈ p.1, 0 ≤ x := dom_nonneg_of_wtOfDynkin_isDominantIntegral M hp_len (hp1 ▸ hdom_wt)
      have hp_val : p.2 = (c (wtOfDynkin M p.1) : ℤ) := (lookupCoeff_mem_of_nodup hnd hp).symm.trans (hlu_eq p.1 hp_len hp_dom)
      have hp_nz : p.2 ≠ 0 := hnz p hp
      exact ⟨hp_len, hp_dom, by omega, hp_val⟩
  refine ⟨hnd, hout_spec, hlu_eq, fun ν hν => ?_⟩
  obtain ⟨eta, heta_len, heta_dom, hwt⟩ := exists_wt_of_isDominantIntegral M (hc_dom ν hν)
  have hne0 : lookupCoeff out eta ≠ 0 := by
    rw [hlu_eq eta heta_len heta_dom, hwt]; exact Int.natCast_ne_zero.mpr (Finsupp.mem_support_iff.mp hν)
  exact ⟨(eta, lookupCoeff out eta), mem_of_lookupCoeff_ne_zero hne0, hwt⟩

/-- **Certified Brauer–Klimyk Tensor-Product Refinement Theorem:** whenever
`certifiedBrauerKlimyk R posRoots lam mu = some out`, `out` is a duplicate-free list of dominant
weights of length `R.rank` whose coefficients match `formalChar H (V_lam ⊗ V_mu) = irredCharSum b c`. -/
theorem certifiedBrauerKlimyk_eq_tensor_decomp
    {M : RootSysModel b R} {posRoots : List PosRoot} (hpos : CertifiedPosRoots M posRoots)
    {lam mu : Wt} (hlam_len : lam.length = R.rank) (hlam_dom : ∀ x ∈ lam, 0 ≤ x)
    (hmu_len : mu.length = R.rank) (hmu_dom : ∀ x ∈ mu, 0 ≤ x)
    {c : Dual K H →₀ ℕ} (hc_dom : ∀ ν ∈ c.support, IsDominantIntegral b ν)
    (hdecomp :
      letI := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hlam_len hlam_dom)
      letI := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hmu_len hmu_dom)
      formalChar H (SimpleHighestWeight b (wtOfDynkin M lam) ⊗[K]
        SimpleHighestWeight b (wtOfDynkin M mu)) = irredCharSum b c)
    {out : CharPoly} (hcert : certifiedBrauerKlimyk R posRoots lam mu = some out) :
    (out.map Prod.fst).Nodup ∧
    (∀ p ∈ out, p.1.length = R.rank ∧ (∀ x ∈ p.1, 0 ≤ x) ∧ 0 < p.2 ∧ p.2 = (c (wtOfDynkin M p.1) : ℤ)) ∧
    (∀ eta : Wt, eta.length = R.rank → (∀ x ∈ eta, 0 ≤ x) → lookupCoeff out eta = (c (wtOfDynkin M eta) : ℤ)) ∧
    (∀ ν ∈ c.support, ∃ p ∈ out, wtOfDynkin M p.1 = ν) := by
  let _ := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hlam_len hlam_dom)
  let _ := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hmu_len hmu_dom)
  unfold certifiedBrauerKlimyk at hcert; dsimp only at hcert
  split_ifs at hcert with hle
  · cases hch : freudenthalCharCert R posRoots lam with
    | none => rw [hch] at hcert; cases hcert
    | some ch =>
      rw [hch] at hcert; dsimp only at hcert
      refine certifiedBrauerKlimyk_ordered hpos hlam_len hlam_dom hmu_len hmu_dom hc_dom ?_ hch hcert
      rw [formalChar_tensorProduct, mul_comm, ← formalChar_tensorProduct]; exact hdecomp
  · cases hch : freudenthalCharCert R posRoots mu with
    | none => rw [hch] at hcert; cases hcert
    | some ch =>
      rw [hch] at hcert; dsimp only at hcert
      exact certifiedBrauerKlimyk_ordered hpos hmu_len hmu_dom hlam_len hlam_dom hc_dom hdecomp hch hcert

private lemma irredCharSum_add' (c₁ c₂ : Dual K H →₀ ℕ) :
    irredCharSum b (c₁ + c₂) = irredCharSum b c₁ + irredCharSum b c₂ := by
  classical
  let f (η : Dual K H) : AddMonoidAlgebra ℤ (Dual K H) :=
    if h : IsDominantIntegral b η then letI := simpleHighestWeight_finiteDimensional b h; formalChar H (SimpleHighestWeight b η) else 0
  have hsub (c : Dual K H →₀ ℕ) {S : Finset (Dual K H)} (hS : c.support ⊆ S) : irredCharSum b c = ∑ η ∈ S, (c η : ℤ) • f η :=
    Finset.sum_subset hS fun η _ hnot => by simp [Finsupp.notMem_support_iff.mp hnot]
  rw [hsub (c₁ + c₂) Finsupp.support_add, hsub c₁ Finset.subset_union_left, hsub c₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp [Finsupp.add_apply, add_smul]

private lemma irredCharSum_smul' (n : ℕ) (c : Dual K H →₀ ℕ) : irredCharSum b (n • c) = (n : ℤ) • irredCharSum b c := by
  induction n with
  | zero => simp [irredCharSum]
  | succ k ih => rw [succ_nsmul, irredCharSum_add', ih, Nat.cast_succ, add_smul, one_smul]

private lemma irredCharSum_finset_sum' {α : Type*} (S : Finset α) (g : α → (Dual K H →₀ ℕ)) :
    irredCharSum b (∑ x ∈ S, g x) = ∑ x ∈ S, irredCharSum b (g x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [irredCharSum]
  | insert a s ha ih => rw [Finset.sum_insert ha, irredCharSum_add', ih, Finset.sum_insert ha]

/-- **Quartic Singlet Exact Refinement Theorem:** for any finite-dimensional split semisimple
`[LieAlgebra.IsKilling K L]` Lie algebra carrying `M : RootSysModel b R` and
`hpos : CertifiedPosRoots M posRoots`, dominant integral `l1, l2, l3, l4` of length `R.rank`, and
any dominant decomposition `c4` of `((V_{l1} ⊗ V_{l2}) ⊗ V_{l3}) ⊗ V_{l4}`, whenever
`certifiedQuarticSingletMult R posRoots l1 l2 l3 l4 = some m`, we have `m = (c4 0 : ℤ)`. -/
theorem certifiedQuarticSingletMult_eq_true_mult
    {M : RootSysModel b R} {posRoots : List PosRoot} (hpos : CertifiedPosRoots M posRoots)
    {l1 l2 l3 l4 : Wt}
    (h1_len : l1.length = R.rank) (h1_dom : ∀ x ∈ l1, 0 ≤ x)
    (h2_len : l2.length = R.rank) (h2_dom : ∀ x ∈ l2, 0 ≤ x)
    (h3_len : l3.length = R.rank) (h3_dom : ∀ x ∈ l3, 0 ≤ x)
    (h4_len : l4.length = R.rank) (h4_dom : ∀ x ∈ l4, 0 ≤ x)
    {c4 : Dual K H →₀ ℕ} (hc4_dom : ∀ μ ∈ c4.support, IsDominantIntegral b μ)
    (hdecomp4 :
      letI := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M h1_len h1_dom)
      letI := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M h2_len h2_dom)
      letI := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M h3_len h3_dom)
      letI := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M h4_len h4_dom)
      formalChar H (((SimpleHighestWeight b (wtOfDynkin M l1) ⊗[K]
        SimpleHighestWeight b (wtOfDynkin M l2)) ⊗[K]
        SimpleHighestWeight b (wtOfDynkin M l3)) ⊗[K]
        SimpleHighestWeight b (wtOfDynkin M l4)) = irredCharSum b c4)
    {m : Int} (hcert : certifiedQuarticSingletMult R posRoots l1 l2 l3 l4 = some m) :
    m = (c4 0 : ℤ) := by
  classical
  have : Finite (rootSystem H).weylGroup := finite_weylGroup_charZero (H := H)
  let _ : Fintype (rootSystem H).weylGroup := Fintype.ofFinite _
  have hV := fun l (hl : l.length = R.rank) (hd : ∀ x ∈ l, 0 ≤ x) =>
    simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hl hd)
  let _ := hV l1 h1_len h1_dom; let _ := hV l2 h2_len h2_dom; let _ := hV l3 h3_len h3_dom; let _ := hV l4 h4_len h4_dom
  set V12 := SimpleHighestWeight b (wtOfDynkin M l1) ⊗[K] SimpleHighestWeight b (wtOfDynkin M l2)
  set V34 := SimpleHighestWeight b (wtOfDynkin M l3) ⊗[K] SimpleHighestWeight b (wtOfDynkin M l4)
  unfold certifiedQuarticSingletMult at hcert
  cases hbk12 : certifiedBrauerKlimyk R posRoots l1 l2 with
  | none => rw [hbk12] at hcert; cases hcert
  | some c12 =>
    cases hbk34 : certifiedBrauerKlimyk R posRoots l3 l4 with
    | none => rw [hbk12, hbk34] at hcert; cases hcert
    | some c34 =>
      rw [hbk12, hbk34] at hcert
      obtain ⟨d12, ⟨hd12_dom, hdec12⟩, _⟩ := exists_unique_formalChar_irred_decomp b V12
      obtain ⟨d34, ⟨hd34_dom, hdec34⟩, _⟩ := exists_unique_formalChar_irred_decomp b V34
      obtain ⟨hnd12, hspec12, _, hcomp12⟩ := certifiedBrauerKlimyk_eq_tensor_decomp hpos h1_len h1_dom h2_len h2_dom hd12_dom hdec12 hbk12
      obtain ⟨_, _, hlu34, _⟩ := certifiedBrauerKlimyk_eq_tensor_decomp hpos h3_len h3_dom h4_len h4_dom hd34_dom hdec34 hbk34
      obtain ⟨hduals, hm_sum⟩ := quarticFoldCert_spec hcert
      let cTerm : Dual K H → (Dual K H →₀ ℕ) := fun ν =>
        if hν : IsDominantIntegral b ν then
          letI := simpleHighestWeight_finiteDimensional b hν
          (exists_unique_formalChar_irred_decomp b (V34 ⊗[K] SimpleHighestWeight b ν)).choose
        else 0
      have hcTerm_dom : ∀ ν (hν : IsDominantIntegral b ν), ∀ η ∈ (cTerm ν).support, IsDominantIntegral b η := fun ν hν => by
        simp only [cTerm, dif_pos hν]; let _ := simpleHighestWeight_finiteDimensional b hν
        exact (exists_unique_formalChar_irred_decomp b (V34 ⊗[K] SimpleHighestWeight b ν)).choose_spec.1.1
      have hcTerm_eq : ∀ ν (hν : IsDominantIntegral b ν), letI := simpleHighestWeight_finiteDimensional b hν
          formalChar H (V34 ⊗[K] SimpleHighestWeight b ν) = irredCharSum b (cTerm ν) := fun ν hν => by
        simp only [cTerm, dif_pos hν]; let _ := simpleHighestWeight_finiteDimensional b hν
        exact (exists_unique_formalChar_irred_decomp b (V34 ⊗[K] SimpleHighestWeight b ν)).choose_spec.1.2
      let cTotal : Dual K H →₀ ℕ := ∑ ν ∈ d12.support, d12 ν • cTerm ν
      have hcTotal_dom : ∀ η ∈ cTotal.support, IsDominantIntegral b η := fun η hη => by
        have hne : (∑ ν ∈ d12.support, (d12 ν • cTerm ν) η) ≠ 0 := by
          simpa only [cTotal, Finsupp.mem_support_iff, Finsupp.finsetSum_apply] using hη
        obtain ⟨ν, hν, hνne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        exact hcTerm_dom ν (hd12_dom ν hν) η (Finsupp.mem_support_iff.mpr fun h0 => by simp [h0] at hνne)
      have hcTotal_eq : formalChar H ((V12 ⊗[K] SimpleHighestWeight b (wtOfDynkin M l3)) ⊗[K]
          SimpleHighestWeight b (wtOfDynkin M l4)) = irredCharSum b cTotal := by
        have hreassoc : formalChar H ((V12 ⊗[K] SimpleHighestWeight b (wtOfDynkin M l3)) ⊗[K]
            SimpleHighestWeight b (wtOfDynkin M l4)) = irredCharSum b d12 * formalChar H V34 := by
          rw [formalChar_tensorProduct, formalChar_tensorProduct, mul_assoc,
            ← formalChar_tensorProduct (H := H) (M := SimpleHighestWeight b (wtOfDynkin M l3)), hdec12]
        rw [hreassoc, irredCharSum_finset_sum', irredCharSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ν hν => ?_
        have hν_dom := hd12_dom ν hν; let _ := simpleHighestWeight_finiteDimensional b hν_dom
        rw [dif_pos hν_dom, smul_mul_assoc, irredCharSum_smul', ← hcTerm_eq ν hν_dom,
          formalChar_tensorProduct H (M := V34), mul_comm]
      obtain ⟨_, _, huniq4⟩ := exists_unique_formalChar_irred_decomp b
        ((V12 ⊗[K] SimpleHighestWeight b (wtOfDynkin M l3)) ⊗[K] SimpleHighestWeight b (wtOfDynkin M l4))
      have hc4_eq : c4 = cTotal := (huniq4 c4 ⟨hc4_dom, hdecomp4⟩).trans (huniq4 cTotal ⟨hcTotal_dom, hcTotal_eq⟩).symm
      have hc4_zero : (c4 0 : ℤ) = ∑ ν ∈ d12.support, (d12 ν : ℤ) * (cTerm ν 0 : ℤ) := by
        rw [hc4_eq]; simp only [cTotal, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
      rw [hc4_zero, hm_sum, zero_add, list_map_sum_eq_finset_sum _ hnd12.of_map]
      refine Finset.sum_bij (fun p _ => wtOfDynkin M p.1)
        (fun p hp => by have ⟨_, _, hpos_p, heq_p⟩ := hspec12 p (List.mem_toFinset.mp hp); exact Finsupp.mem_support_iff.mpr (by omega))
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have s₁ := hspec12 p₁ (List.mem_toFinset.mp hp₁); have s₂ := hspec12 p₂ (List.mem_toFinset.mp hp₂)
          exact Prod.ext (wtOfDynkin_injective M s₁.1 s₂.1 heq) (by rw [s₁.2.2.2, s₂.2.2.2, heq]))
        (fun ν hν => by obtain ⟨p, hp, rfl⟩ := hcomp12 ν hν; exact ⟨p, List.mem_toFinset.mpr hp, rfl⟩)
        fun p hp => ?_
      have hp' := List.mem_toFinset.mp hp
      obtain ⟨hp_len, hp_dom, _, hp_eq⟩ := hspec12 p hp'
      obtain ⟨nuDual, hdualCert⟩ := hduals p hp'
      obtain ⟨hD_len, hD_dom, hdual⟩ := dualWeightCert_refines M hp_len hp_dom hdualCert
      have hν_dom := wtOfDynkin_isDominantIntegral M hp_len hp_dom
      let _ := simpleHighestWeight_finiteDimensional b hν_dom
      let _ := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hD_len hD_dom)
      have _ : LieModule.IsIrreducible K L (SimpleHighestWeight b (wtOfDynkin M nuDual)) :=
        simpleHighestWeight_isIrreducible b (wtOfDynkin M nuDual)
      have htri := trilinear_singlet_eq_tensor_dual b (simpleGen_isHighestWeightVector b (wtOfDynkin M nuDual))
        hdual hd34_dom hdec34 (hcTerm_dom (wtOfDynkin M p.1) hν_dom) (hcTerm_eq (wtOfDynkin M p.1) hν_dom)
      rw [hdualCert]; dsimp only; rw [hp_eq, hlu34 nuDual hD_len hD_dom, htri]

end
end QuarticRefinement

/-! ### 3. Concrete Non-Vacuity Instantiation on `sl₂(ℂ)` -/

section SL2QuarticConcrete
noncomputable section

open scoped TensorProduct BigOperators
open LieAlgebra LieAlgebra.IsKilling Module
open EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.VermaModuleExistence
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.CartanWeylExistence
open EverythingIsALie.Lie.SU2SpinRepBridge EverythingIsALie.Lie.BrauerKlimykTensorFormula

private abbrev sl2Mod (w : Wt) := SimpleHighestWeight sl2PosBase (wtOfDynkin sl2RootSysModel w)
private abbrev sl2FD (w : Wt) (hl : w.length = rsSU2.rank) (hd : ∀ x ∈ w, 0 ≤ x) : FiniteDimensional ℂ (sl2Mod w) :=
  simpleHighestWeight_finiteDimensional sl2PosBase (wtOfDynkin_isDominantIntegral sl2RootSysModel hl hd)

/-- **Concrete Non-Vacuity Theorem on `sl₂(ℂ)`:** instantiates
`certifiedQuarticSingletMult_eq_true_mult` on actual Mathlib `SimpleHighestWeight` modules of
`SpecialLinear.sl (Fin 2) ℂ`, proving `mult(0, 2⊗2⊗2⊗2) = 2`, `mult(0, 3⊗3⊗2⊗2) = 2`,
`mult(0, 4⊗2⊗2⊗2) = 1`, and `mult(0, 2⊗2⊗2⊗3) = 0`. -/
theorem sl2_quartic_singlet_concrete_nonvacuity :
    (∀ c4 : Dual ℂ (sl2CartanLie ℂ) →₀ ℕ, (∀ μ ∈ c4.support, IsDominantIntegral sl2PosBase μ) →
      (letI := sl2FD [1] rfl (by decide)
       formalChar (sl2CartanLie ℂ) (((sl2Mod [1] ⊗[ℂ] sl2Mod [1]) ⊗[ℂ] sl2Mod [1]) ⊗[ℂ] sl2Mod [1]) = irredCharSum sl2PosBase c4) →
      (c4 0 : ℤ) = 2) ∧
    (∀ c4 : Dual ℂ (sl2CartanLie ℂ) →₀ ℕ, (∀ μ ∈ c4.support, IsDominantIntegral sl2PosBase μ) →
      (letI := sl2FD [2] rfl (by decide); letI := sl2FD [1] rfl (by decide)
       formalChar (sl2CartanLie ℂ) (((sl2Mod [2] ⊗[ℂ] sl2Mod [2]) ⊗[ℂ] sl2Mod [1]) ⊗[ℂ] sl2Mod [1]) = irredCharSum sl2PosBase c4) →
      (c4 0 : ℤ) = 2) ∧
    (∀ c4 : Dual ℂ (sl2CartanLie ℂ) →₀ ℕ, (∀ μ ∈ c4.support, IsDominantIntegral sl2PosBase μ) →
      (letI := sl2FD [3] rfl (by decide); letI := sl2FD [1] rfl (by decide)
       formalChar (sl2CartanLie ℂ) (((sl2Mod [3] ⊗[ℂ] sl2Mod [1]) ⊗[ℂ] sl2Mod [1]) ⊗[ℂ] sl2Mod [1]) = irredCharSum sl2PosBase c4) →
      (c4 0 : ℤ) = 1) ∧
    (∀ c4 : Dual ℂ (sl2CartanLie ℂ) →₀ ℕ, (∀ μ ∈ c4.support, IsDominantIntegral sl2PosBase μ) →
      (letI := sl2FD [1] rfl (by decide); letI := sl2FD [2] rfl (by decide)
       formalChar (sl2CartanLie ℂ) (((sl2Mod [1] ⊗[ℂ] sl2Mod [1]) ⊗[ℂ] sl2Mod [1]) ⊗[ℂ] sl2Mod [2]) = irredCharSum sl2PosBase c4) →
      (c4 0 : ℤ) = 0) :=
  ⟨fun _ hc hdec => (certifiedQuarticSingletMult_eq_true_mult sl2CertifiedPosRoots
      (l1 := [1]) (l2 := [1]) (l3 := [1]) (l4 := [1]) rfl (by decide) rfl (by decide) rfl (by decide) rfl (by decide) hc hdec (by decide)).symm,
   fun _ hc hdec => (certifiedQuarticSingletMult_eq_true_mult sl2CertifiedPosRoots
      (l1 := [2]) (l2 := [2]) (l3 := [1]) (l4 := [1]) rfl (by decide) rfl (by decide) rfl (by decide) rfl (by decide) hc hdec (by decide)).symm,
   fun _ hc hdec => (certifiedQuarticSingletMult_eq_true_mult sl2CertifiedPosRoots
      (l1 := [3]) (l2 := [1]) (l3 := [1]) (l4 := [1]) rfl (by decide) rfl (by decide) rfl (by decide) rfl (by decide) hc hdec (by decide)).symm,
   fun _ hc hdec => (certifiedQuarticSingletMult_eq_true_mult sl2CertifiedPosRoots
      (l1 := [1]) (l2 := [1]) (l3 := [1]) (l4 := [2]) rfl (by decide) rfl (by decide) rfl (by decide) rfl (by decide) hc hdec (by decide)).symm⟩

end
end SL2QuarticConcrete

/-! ### 4. Multi-Algebra Kernel-Verified Quartic Suite (`decide`) -/

/-- Eight-algebra kernel-verified quartic singlet suite (`SU(2)`, `SU(3)`, `SU(4)`, `SU(5)`,
`Sp(2)`, `G₂`, `SO(7)`, `SO(10)`) confirming `certifiedQuarticSingletMult` terminates cleanly
with `some m` on every benchmark quartic tensor product. -/
theorem certified_quartic_singlet_suite :
    (certifiedQuarticSingletMult rsSU2 (generatePosRoots rsSU2) [1] [1] [1] [1] = some 2 ∧
     certifiedQuarticSingletMult rsSU2 (generatePosRoots rsSU2) [2] [2] [2] [2] = some 3 ∧
     certifiedQuarticSingletMult rsSU2 (generatePosRoots rsSU2) [2] [2] [1] [1] = some 2 ∧
     certifiedQuarticSingletMult rsSU2 (generatePosRoots rsSU2) [3] [1] [1] [1] = some 1 ∧
     certifiedQuarticSingletMult rsSU2 (generatePosRoots rsSU2) [1] [1] [1] [2] = some 0) ∧
    (certifiedQuarticSingletMult rsSU3 (generatePosRoots rsSU3) [1, 0] [0, 1] [1, 0] [0, 1] = some 2 ∧
     certifiedQuarticSingletMult rsSU3 (generatePosRoots rsSU3) [1, 1] [1, 1] [1, 0] [0, 1] = some 3 ∧
     certifiedQuarticSingletMult rsSU3 (generatePosRoots rsSU3) [1, 0] [1, 0] [1, 0] [1, 0] = some 0) ∧
    (certifiedQuarticSingletMult rsSU4 (generatePosRoots rsSU4) [1, 0, 0] [0, 0, 1] [1, 0, 0] [0, 0, 1] = some 2 ∧
     certifiedQuarticSingletMult rsSU4 (generatePosRoots rsSU4) [0, 1, 0] [0, 1, 0] [0, 1, 0] [0, 1, 0] = some 3) ∧
    (certifiedQuarticSingletMult rsSU5 (generatePosRoots rsSU5) [1, 0, 0, 0] [0, 0, 0, 1] [1, 0, 0, 0] [0, 0, 0, 1] = some 2 ∧
     certifiedQuarticSingletMult rsSU5 (generatePosRoots rsSU5) [0, 1, 0, 0] [0, 0, 1, 0] [1, 0, 0, 0] [0, 0, 0, 1] = some 2) ∧
    (certifiedQuarticSingletMult rsSp2 (generatePosRoots rsSp2) [1, 0] [1, 0] [1, 0] [1, 0] = some 3 ∧
     certifiedQuarticSingletMult rsSp2 (generatePosRoots rsSp2) [0, 1] [0, 1] [1, 0] [1, 0] = some 2) ∧
    (certifiedQuarticSingletMult rsG2 (generatePosRoots rsG2) [1, 0] [1, 0] [1, 0] [1, 0] = some 4) ∧
    (certifiedQuarticSingletMult rsSO7 (generatePosRoots rsSO7) [1, 0, 0] [1, 0, 0] [1, 0, 0] [1, 0, 0] = some 3 ∧
     certifiedQuarticSingletMult rsSO7 (generatePosRoots rsSO7) [0, 0, 1] [0, 0, 1] [1, 0, 0] [1, 0, 0] = some 2) ∧
    (certifiedQuarticSingletMult rsSO10 (generatePosRoots rsSO10) [1, 0, 0, 0, 0] [1, 0, 0, 0, 0] [1, 0, 0, 0, 0] [1, 0, 0, 0, 0] = some 3 ∧
     certifiedQuarticSingletMult rsSO10 (generatePosRoots rsSO10) [0, 0, 0, 1, 0] [0, 0, 0, 0, 1] [1, 0, 0, 0, 0] [1, 0, 0, 0, 0] = some 2) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end EverythingIsALie.Foundations.Translators