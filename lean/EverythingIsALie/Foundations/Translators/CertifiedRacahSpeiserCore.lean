/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Foundations.Translators.CertifiedFreudenthalRefinement

/-!
# Certified Dominant-Chamber Reflection and Opposition-Dual Core

Self-checking executable components and single-step refinement theorems underlying the certified
Racah–Speiser and trilinear singlet multiplicity engine:

1. **Certified Reflection and Opposition Dual (`RSOutcome`, `reflectDomStrictCert`,
   `applySimpleWord`, `dualWeightCert`, `racahSpeiserFoldCert`, `certifiedRacahSpeiserMult`,
   `certifiedTrilinearSingletMult`)** with exact syntactic equivalence against `reflectDomStrict`,
   `racahSpeiserMultWith`, and `trilinearSingletMult`.
2. **Abstract Refinement (`reflectDomStrictCert_refines`, `dualWeightCert_refines`)**: proves on
   any split semisimple `[LieAlgebra.IsKilling K L]` Lie algebra carrying a `RootSysModel b R` that
   dominant-chamber reflection produces valid Weyl-group wall/chamber witnesses and `dualWeightCert`
   certifies the exact weight-negated character identity
   `(formalChar H (SimpleHighestWeight b (wtOfDynkin M nu))).coeff γ = (formalChar H (SimpleHighestWeight b (wtOfDynkin M nuDual))).coeff (-γ)`.
-/

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

/-! ### 1. Certified Dominant-Chamber Reflection, Opposition Dual, and Executable Equivalence -/

/-- Outcome of certified dominant-chamber reflection of a Dynkin weight: either hits a reflection
hyperplane (`wall`), lands strictly inside the dominant chamber (`dom`), or runs out of fuel. -/
inductive RSOutcome where
  | wall (word : List Nat) (wallIdx : Nat)
  | dom (word : List Nat) (target : Wt)
  | outOfFuel
  deriving DecidableEq, Repr

/-- Self-checking dominant-chamber reflection recording the exact simple-reflection word `word`
(in left-application order) and wall index. -/
def reflectDomStrictCert (cartan : List (List Int)) : Nat → Wt → List Nat → RSOutcome
  | 0, _, _ => .outOfFuel
  | fuel + 1, x, acc =>
    match firstZeroIdx x 0 with
    | some i => .wall acc i
    | none => match firstNegIdx x 0 with
      | none => .dom acc x
      | some i => reflectDomStrictCert cartan fuel (reflectSimple cartan i x) (i :: acc)

/-- Applies a word of simple reflections (head applied outermost, matching `simpleWord`) to a
Dynkin-coordinate weight `x`. -/
def applySimpleWord (cartan : List (List Int)) : List Nat → Wt → Wt
  | [], x => x
  | i :: rest, x => reflectSimple cartan i (applySimpleWord cartan rest x)

/-- Self-checking dual-weight certificate: computes `nuDual := dualWeightWith R posRoots.length nu`,
checks dominance and rank length, extracts a longest-element reflection word `W` by reflecting `-ρ`
into the strictly dominant chamber, verifies that `W` maps every negative simple root to a simple
root, and verifies `W • (-nu) = nuDual`. -/
def dualWeightCert (R : RootSys) (posRoots : List PosRoot) (nu : Wt) : Option Wt :=
  let nuDual := dualWeightWith R posRoots.length nu
  if nuDual.length != R.rank || (firstNegIdx nuDual 0).isSome then none
  else
    let rho := List.replicate R.rank (1 : Int)
    match reflectDomStrictCert R.cartan (posRoots.length + 1) (vecNeg rho) [] with
    | .dom W _ =>
      let simpleRows := (List.range R.rank).map (getRow R.cartan)
      let okRoots := simpleRows.all fun r => simpleRows.contains (applySimpleWord R.cartan W (vecNeg r))
      if okRoots && applySimpleWord R.cartan W (vecNeg nu) == nuDual then some nuDual else none
    | _ => none

/-- Certified Racah–Speiser summation fold returning `none` if any reflection runs out of fuel. -/
def racahSpeiserFoldCert (R : RootSys) (fuel : Nat) (mu rho target : Wt) :
    CharPoly → Int → Option Int
  | [], acc => some acc
  | (γ, m) :: rest, acc =>
    match reflectDomStrictCert R.cartan fuel (vecAdd (vecAdd mu γ) rho) [] with
    | .outOfFuel => none
    | .wall _ _ => racahSpeiserFoldCert R fuel mu rho target rest acc
    | .dom W xDom =>
      let acc' := if xDom == target then acc + (-1 : Int) ^ W.length * m else acc
      racahSpeiserFoldCert R fuel mu rho target rest acc'

/-- Certified Racah–Speiser multiplicity `mult(V_eta, V_mu ⊗ V_lam)` returning `some m` only when
Freudenthal expansion and every dominant-chamber reflection terminate cleanly. -/
def certifiedRacahSpeiserMult (R : RootSys) (posRoots : List PosRoot) (lam mu eta : Wt) : Option Int :=
  match freudenthalCharCert R posRoots lam with
  | none => none
  | some ch =>
    let rho := List.replicate R.rank (1 : Int)
    racahSpeiserFoldCert R (posRoots.length + 1) mu rho (vecAdd eta rho) ch 0

/-- Certified trilinear singlet multiplicity `mult(1, V_lam ⊗ V_mu ⊗ V_nu)` using the exact same
smallest-leg permutation `(a, b, c)` as `trilinearSingletMult`. -/
def certifiedTrilinearSingletMult (R : RootSys) (posRoots : List PosRoot) (lam mu nu : Wt) : Option Int :=
  let d1 := weylDimWith R posRoots lam
  let d2 := weylDimWith R posRoots mu
  let d3 := weylDimWith R posRoots nu
  let (a, b, c) := if d1 ≤ d2 && d1 ≤ d3 then (lam, mu, nu) else if d2 ≤ d3 then (mu, lam, nu) else (nu, lam, mu)
  match dualWeightCert R posRoots c with
  | none => none
  | some cDual => certifiedRacahSpeiserMult R posRoots a b cDual

lemma firstZeroIdx_some : ∀ {xs : List Int} {i j : Nat},
    firstZeroIdx xs i = some j → i ≤ j ∧ j < i + xs.length ∧ getInt xs (j - i) = 0
  | [], _, _, h => by simp [firstZeroIdx] at h
  | x :: xs, i, j, h => by
    dsimp [firstZeroIdx] at h; split_ifs at h with hx
    · cases h; exact ⟨le_rfl, by simp, by simpa [getInt] using hx⟩
    · obtain ⟨h1, h2, h3⟩ := firstZeroIdx_some h
      exact ⟨by omega, by simp; omega, by rw [show j - i = (j - (i + 1)) + 1 by omega]; simpa [getInt] using h3⟩

lemma firstZeroIdx_none : ∀ {xs : List Int} {i : Nat}, firstZeroIdx xs i = none → ∀ x ∈ xs, x ≠ 0
  | [], _, _, _, hx => by cases hx
  | x :: xs, i, h, y, hy => by
    dsimp [firstZeroIdx] at h; split_ifs at h with hx
    exact (List.mem_cons.mp hy).elim (fun hyx => by simpa [hyx] using hx) (firstZeroIdx_none h y)

/-- Whenever `reflectDomStrictCert` does not run out of fuel, it agrees with `reflectDomStrict`. -/
theorem reflectDomStrictCert_eq_reflectDomStrict (cartan : List (List Int)) :
    ∀ (fuel : Nat) (x : Wt) (acc : List Nat),
      match reflectDomStrictCert cartan fuel x acc with
      | .outOfFuel => True
      | .wall _ _ => reflectDomStrict cartan fuel x ((-1 : Int) ^ acc.length) = none
      | .dom W xDom => reflectDomStrict cartan fuel x ((-1 : Int) ^ acc.length) =
          some (xDom, (-1 : Int) ^ W.length)
  | 0, _, _ => trivial
  | fuel + 1, x, acc => by
    dsimp [reflectDomStrictCert, reflectDomStrict]
    cases hz : firstZeroIdx x 0 with
    | some i => simp
    | none =>
      cases hn : firstNegIdx x 0 with
      | none => simp
      | some i =>
        have ih := reflectDomStrictCert_eq_reflectDomStrict cartan fuel (reflectSimple cartan i x) (i :: acc)
        have hsgn : -((-1 : Int) ^ acc.length) = (-1 : Int) ^ (i :: acc).length := by
          rw [List.length_cons, pow_succ']; ring
        simpa [hsgn] using ih

lemma dualWeightCert_eq_dualWeightWith {R : RootSys} {posRoots : List PosRoot}
    {nu nuDual : Wt} (h : dualWeightCert R posRoots nu = some nuDual) :
    nuDual = dualWeightWith R posRoots.length nu := by
  unfold dualWeightCert at h; dsimp only at h
  split_ifs at h with hbad
  cases hr : reflectDomStrictCert R.cartan (posRoots.length + 1) (vecNeg (List.replicate R.rank 1)) [] <;>
    rw [hr] at h <;> dsimp only at h
  · simp at h
  · split_ifs at h; cases h; rfl
  · simp at h

private lemma racahSpeiserFoldCert_eq_foldl {R : RootSys} {fuel : Nat} {mu rho target : Wt} :
    ∀ {ch : CharPoly} {acc out : Int},
      racahSpeiserFoldCert R fuel mu rho target ch acc = some out →
      out = ch.foldl (fun a (γ, m) =>
        match reflectDomStrict R.cartan fuel (vecAdd (vecAdd mu γ) rho) 1 with
        | none => a
        | some (xDom, sgn) => if xDom == target then a + sgn * m else a) acc
  | [], _, _, h => by cases h; rfl
  | (γ, m) :: rest, acc, out, h => by
    dsimp [racahSpeiserFoldCert] at h
    have heq := reflectDomStrictCert_eq_reflectDomStrict R.cartan fuel (vecAdd (vecAdd mu γ) rho) []
    cases hr : reflectDomStrictCert R.cartan fuel (vecAdd (vecAdd mu γ) rho) [] <;>
      rw [hr] at h heq <;> simp only [List.length_nil, pow_zero] at heq <;> dsimp only at h heq
    · rw [List.foldl_cons]; dsimp only; rw [heq]; exact racahSpeiserFoldCert_eq_foldl h
    · rw [List.foldl_cons]; dsimp only; rw [heq]; exact racahSpeiserFoldCert_eq_foldl h
    · cases h

/-- Whenever `certifiedRacahSpeiserMult` returns `some m`, `m` equals `racahSpeiserMultWith`. -/
theorem certifiedRacahSpeiserMult_eq_racahSpeiserMultWith {R : RootSys} {posRoots : List PosRoot}
    {lam mu eta : Wt} {m : Int} (h : certifiedRacahSpeiserMult R posRoots lam mu eta = some m) :
    m = racahSpeiserMultWith R posRoots lam mu eta := by
  unfold certifiedRacahSpeiserMult at h; unfold racahSpeiserMultWith
  cases hch : freudenthalCharCert R posRoots lam with
  | none => rw [hch] at h; cases h
  | some ch =>
    rw [hch] at h; dsimp only at h
    rw [← freudenthalCharCert_eq_freudenthalCharWith hch]
    exact racahSpeiserFoldCert_eq_foldl h

/-- Whenever `certifiedTrilinearSingletMult` returns `some m`, `m` equals `trilinearSingletMult`. -/
theorem certifiedTrilinearSingletMult_eq_trilinearSingletMult {R : RootSys} {lam mu nu : Wt} {m : Int}
    (h : certifiedTrilinearSingletMult R (generatePosRoots R) lam mu nu = some m) :
    m = trilinearSingletMult R lam mu nu := by
  unfold certifiedTrilinearSingletMult at h; unfold trilinearSingletMult
  dsimp only at h ⊢
  set posRoots := generatePosRoots R
  set d1 := weylDimWith R posRoots lam
  set d2 := weylDimWith R posRoots mu
  set d3 := weylDimWith R posRoots nu
  split_ifs at h ⊢ with h1 h2 <;>
  · cases hd : dualWeightCert R posRoots _ with
    | none => rw [hd] at h; cases h
    | some cDual =>
      rw [hd] at h; dsimp only at h
      rw [← dualWeightCert_eq_dualWeightWith hd]
      exact certifiedRacahSpeiserMult_eq_racahSpeiserMultWith h

/-! ### 2. Abstract Refinement of Dominant-Chamber Reflection and Opposition Dual -/

section CoreRefinement
noncomputable section

open scoped BigOperators EverythingIsALie.Lie.WeylGroupWeightInvariance
open LieAlgebra LieAlgebra.IsKilling LieModule Module RootPairing
open EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.VermaModuleExistence
open EverythingIsALie.Lie.WeylDimension (weylRho)
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.CartanWeylExistence
open EverythingIsALie.Lie.SplitTriangularizability EverythingIsALie.Lie.BrauerKlimykTensorFormula

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] {b : (rootSystem H).Base} {R : RootSys}

/-- Converts a list of simple-root indices `< R.rank` into the corresponding `List H.root` via `M`. -/
def wordRoots (M : RootSysModel b R) : (W : List Nat) → (∀ i ∈ W, i < R.rank) → List H.root
  | [], _ => []
  | i :: rest, h => (M.idxEquiv ⟨i, h i List.mem_cons_self⟩).1 ::
      wordRoots M rest (fun j hj => h j (List.mem_cons_of_mem i hj))

lemma wordRoots_length (M : RootSysModel b R) :
    ∀ (W : List Nat) (h : ∀ i ∈ W, i < R.rank), (wordRoots M W h).length = W.length
  | [], _ => rfl
  | _ :: rest, h => by simp [wordRoots, wordRoots_length M rest]

private lemma reflectSimple_length (M : RootSysModel b R) {i : Nat} (hi : i < R.rank)
    {x : Wt} (hx : x.length = R.rank) : (reflectSimple R.cartan i x).length = R.rank := by
  simp [reflectSimple, vecSubScaled, hx, M.row_len ⟨i, hi⟩]

private lemma reflectDomStrictCert_refines_aux (M : RootSysModel b R) {x₀ : Wt} :
    ∀ (fuel : Nat) (y : Wt) (acc : List Nat), y.length = R.rank →
      ∀ (hacc : ∀ j ∈ acc, j < R.rank),
      simpleWord (rootSystem H) (wordRoots M acc hacc) • wtOfDynkin M x₀ = wtOfDynkin M y →
      match reflectDomStrictCert R.cartan fuel y acc with
      | .outOfFuel => True
      | .wall W i => ∃ (hW : ∀ j ∈ W, j < R.rank) (hi : i < R.rank),
          (rootSystem H).coroot' (M.idxEquiv ⟨i, hi⟩).1
            (simpleWord (rootSystem H) (wordRoots M W hW) • wtOfDynkin M x₀) = 0
      | .dom W xDom => xDom.length = R.rank ∧ ∃ (hW : ∀ j ∈ W, j < R.rank),
          IsDominantIntegral b (wtOfDynkin M (vecSub xDom (List.replicate R.rank 1))) ∧
          simpleWord (rootSystem H) (wordRoots M W hW) • wtOfDynkin M x₀ =
            wtOfDynkin M (vecSub xDom (List.replicate R.rank 1)) + weylRho b
  | 0, _, _, _, _, _ => trivial
  | fuel + 1, y, acc, hy, hacc, heq => by
    dsimp [reflectDomStrictCert]
    cases hz : firstZeroIdx y 0 with
    | some i =>
      obtain ⟨_, hilt, h0⟩ := firstZeroIdx_some hz
      simp only [Nat.zero_add, Nat.sub_zero] at hilt h0
      have hi : i < R.rank := by omega
      refine ⟨hacc, hi, ?_⟩
      rw [heq]
      change (rootSystem H).coroot' (M.idxEquiv ⟨i, hi⟩).1 (wtOfDynkin M y) = 0
      rw [wtOfDynkin_coroot' M y ⟨i, hi⟩, h0, Int.cast_zero]
    | none =>
      cases hn : firstNegIdx y 0 with
      | none =>
        have hnz := firstZeroIdx_none hz
        have hnn := firstNegIdx_none hn
        have hsub_len : (vecSub y (List.replicate R.rank 1)).length = R.rank := by simp [vecSub, hy]
        have hsub_dom : ∀ z ∈ vecSub y (List.replicate R.rank 1), 0 ≤ z := fun z hz' => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz'
          have hjr : j < R.rank := by omega
          have hyj : y[j]'(by omega) ∈ y := List.getElem_mem _
          have h1 : y[j]'(by omega) ≠ 0 := hnz _ hyj
          have h2 : 0 ≤ y[j]'(by omega) := hnn _ hyj
          simp only [vecSub, List.getElem_zipWith, List.getElem_replicate]; omega
        refine ⟨hy, hacc, wtOfDynkin_isDominantIntegral M hsub_len hsub_dom, ?_⟩
        rw [heq, wtOfDynkin_sub M hy (List.length_replicate), wtOfDynkin_rho M, sub_add_cancel]
      | some i =>
        obtain ⟨_, hilt, _⟩ := firstNegIdx_some hn
        simp only [Nat.zero_add] at hilt
        have hi : i < R.rank := by omega
        have hacc' : ∀ j ∈ i :: acc, j < R.rank := fun j hj =>
          (List.mem_cons.mp hj).elim (fun h => h ▸ hi) (hacc j)
        have heq' : simpleWord (rootSystem H) (wordRoots M (i :: acc) hacc') • wtOfDynkin M x₀ =
            wtOfDynkin M (reflectSimple R.cartan i y) := by
          have hmul : simpleWord (rootSystem H) (wordRoots M (i :: acc) hacc') =
              weylGroup.ofIdx (rootSystem H) (M.idxEquiv ⟨i, hi⟩).1 *
                simpleWord (rootSystem H) (wordRoots M acc hacc) := by simp [wordRoots, simpleWord]
          rw [hmul, mul_smul, heq, reflectSimple_refines M hi hy]
        exact reflectDomStrictCert_refines_aux M fuel (reflectSimple R.cartan i y) (i :: acc)
          (reflectSimple_length M hi hy) hacc' heq'

/-- **Refinement of `reflectDomStrictCert`:** wall outcomes witness a vanishing simple coroot after
the reflection word, and dominant outcomes witness a dominant integral shifted weight `μ' + ρ`. -/
theorem reflectDomStrictCert_refines (M : RootSysModel b R) {fuel : Nat} {x : Wt}
    (hx : x.length = R.rank) :
    match reflectDomStrictCert R.cartan fuel x [] with
    | .outOfFuel => True
    | .wall W i => ∃ (hW : ∀ j ∈ W, j < R.rank) (hi : i < R.rank),
        (rootSystem H).coroot' (M.idxEquiv ⟨i, hi⟩).1
          (simpleWord (rootSystem H) (wordRoots M W hW) • wtOfDynkin M x) = 0
    | .dom W xDom => xDom.length = R.rank ∧ ∃ (hW : ∀ j ∈ W, j < R.rank),
        IsDominantIntegral b (wtOfDynkin M (vecSub xDom (List.replicate R.rank 1))) ∧
        simpleWord (rootSystem H) (wordRoots M W hW) • wtOfDynkin M x =
          wtOfDynkin M (vecSub xDom (List.replicate R.rank 1)) + weylRho b :=
  reflectDomStrictCert_refines_aux M fuel x [] hx (fun _ h => by cases h) (by simp [wordRoots, simpleWord])

private lemma applySimpleWord_refines (M : RootSysModel b R) :
    ∀ (W : List Nat) (hW : ∀ i ∈ W, i < R.rank) {x : Wt}, x.length = R.rank →
      (applySimpleWord R.cartan W x).length = R.rank ∧
      wtOfDynkin M (applySimpleWord R.cartan W x) =
        simpleWord (rootSystem H) (wordRoots M W hW) • wtOfDynkin M x
  | [], _, _, hx => ⟨hx, by simp [applySimpleWord, wordRoots, simpleWord]⟩
  | i :: rest, hW, x, hx => by
    have hi : i < R.rank := hW i List.mem_cons_self
    have hrest : ∀ j ∈ rest, j < R.rank := fun j hj => hW j (List.mem_cons_of_mem i hj)
    obtain ⟨hlen, hwt⟩ := applySimpleWord_refines M rest hrest hx
    refine ⟨reflectSimple_length M hi hlen, ?_⟩
    have hmul : simpleWord (rootSystem H) (wordRoots M (i :: rest) hW) =
        weylGroup.ofIdx (rootSystem H) (M.idxEquiv ⟨i, hi⟩).1 *
          simpleWord (rootSystem H) (wordRoots M rest hrest) := by simp [wordRoots, simpleWord]
    rw [applySimpleWord, reflectSimple_refines M hi hlen, hwt, hmul, mul_smul]

omit [CharZero K] [FiniteDimensional K L] [IsKilling K L] [IsTriangularizable K H L] in
private lemma isIrreducible_dual {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule L V] [LieModule K L V] [LieModule.IsIrreducible K L V] :
    LieModule.IsIrreducible K L (Module.Dual K V) := by
  have hV_nt : Nontrivial V := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    exact (bot_ne_top : (⊥ : LieSubmodule K L V) ≠ ⊤) (Subsingleton.elim _ _)
  have hD_nt : Nontrivial (Module.Dual K V) :=
    Module.finrank_pos_iff (R := K).mp (by rw [Subspace.dual_finrank_eq]; exact Module.finrank_pos)
  have : Nontrivial (LieSubmodule K L (Module.Dual K V)) :=
    ⟨⟨⊥, ⊤, fun h => by
      obtain ⟨f, g, hfg⟩ := hD_nt
      exact hfg (sub_eq_zero.mp (h ▸ trivial : f - g ∈ (⊥ : LieSubmodule K L (Module.Dual K V))))⟩⟩
  refine ⟨fun S => ?_⟩
  let Sperp : LieSubmodule K L V :=
    { carrier := {v : V | ∀ f ∈ S, f v = 0}
      zero_mem' := fun f _ => map_zero f
      add_mem' := fun {u v} hu hv f hf => by rw [map_add, hu f hf, hv f hf, add_zero]
      smul_mem' := fun c {v} hv f hf => by rw [map_smul, hv f hf, smul_zero]
      lie_mem := fun {x v} hv f hf => by
        have h0 : ⁅x, f⁆ v = 0 := hv ⁅x, f⁆ (S.lie_mem hf)
        rw [Module.Dual.lie_apply] at h0
        exact neg_eq_zero.mp h0 }
  rcases IsSimpleOrder.eq_bot_or_eq_top Sperp with hbot | htop
  · right
    let ev : V →ₗ[K] Module.Dual K S.toSubmodule :=
      { toFun := fun v => ⟨⟨fun f => f.1 v, fun _ _ => rfl⟩, fun _ _ => rfl⟩
        map_add' := fun u v => by ext f; exact map_add f.1 u v
        map_smul' := fun c v => by ext f; exact map_smul f.1 c v }
    have hker : LinearMap.ker ev = Sperp.toSubmodule := by
      ext v; simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, ev,
        LinearMap.coe_mk, AddHom.coe_mk, Subtype.forall]; rfl
    have hker0 : Module.finrank K (LinearMap.ker ev) = 0 := by rw [hker, hbot]; simp
    have hrk := LinearMap.finrank_range_add_finrank_ker ev
    rw [hker0, add_zero] at hrk
    have hle : Module.finrank K (Module.Dual K V) ≤ Module.finrank K S.toSubmodule := by
      rw [Subspace.dual_finrank_eq, ← hrk, ← Subspace.dual_finrank_eq (K := K) (V := S.toSubmodule)]
      exact Submodule.finrank_le _
    exact LieSubmodule.toSubmodule_injective
      (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hle))
  · left
    refine LieSubmodule.toSubmodule_injective (eq_bot_iff.mpr fun f hf => ?_)
    ext v; exact (htop ▸ trivial : v ∈ Sperp) f hf

/-- **Refinement of `dualWeightCert`:** whenever `dualWeightCert R posRoots nu = some nuDual`,
`nuDual` is dominant integral of length `R.rank` and the formal character of
`SimpleHighestWeight b (wtOfDynkin M nuDual)` equals the weight-negated formal character of
`SimpleHighestWeight b (wtOfDynkin M nu)`. -/
theorem dualWeightCert_refines (M : RootSysModel b R) {posRoots : List PosRoot} {nu nuDual : Wt}
    (hnu_len : nu.length = R.rank) (hnu_dom : ∀ x ∈ nu, 0 ≤ x)
    (hcert : dualWeightCert R posRoots nu = some nuDual) :
    nuDual.length = R.rank ∧ (∀ x ∈ nuDual, 0 ≤ x) ∧
    letI : FiniteDimensional K (SimpleHighestWeight b (wtOfDynkin M nu)) :=
      simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hnu_len hnu_dom)
    letI : FiniteDimensional K (SimpleHighestWeight b (wtOfDynkin M nuDual)) :=
      simpleHighestWeight_finiteDimensional b (by
        have hlen_dom : nuDual.length = R.rank ∧ ∀ x ∈ nuDual, 0 ≤ x := by
          unfold dualWeightCert at hcert; dsimp only at hcert
          split_ifs at hcert with hbad
          have h1 : nuDual.length = R.rank ∧ firstNegIdx nuDual 0 = none := by
            have hnb : ¬ (dualWeightWith R posRoots.length nu).length != R.rank ∧
                ¬ (firstNegIdx (dualWeightWith R posRoots.length nu) 0).isSome := by
              simpa [Bool.or_eq_true] using hbad
            have hdn : nuDual = dualWeightWith R posRoots.length nu :=
              dualWeightCert_eq_dualWeightWith (by unfold dualWeightCert; dsimp only; rw [if_neg hbad]; exact hcert)
            rw [hdn]; refine ⟨by simpa using hnb.1, ?_⟩
            cases hfn : firstNegIdx (dualWeightWith R posRoots.length nu) 0 with
            | none => rfl | some _ => exfalso; exact hnb.2 (by simp [hfn])
          exact ⟨h1.1, firstNegIdx_none h1.2⟩
        exact wtOfDynkin_isDominantIntegral M hlen_dom.1 hlen_dom.2)
    ∀ γ : Dual K H,
      (formalChar H (SimpleHighestWeight b (wtOfDynkin M nu))).coeff γ =
        (formalChar H (SimpleHighestWeight b (wtOfDynkin M nuDual))).coeff (-γ) := by
  have hcert' := hcert
  unfold dualWeightCert at hcert'; dsimp only at hcert'
  split_ifs at hcert' with hbad
  have hdn : nuDual = dualWeightWith R posRoots.length nu := dualWeightCert_eq_dualWeightWith hcert
  have hnb : ¬ (dualWeightWith R posRoots.length nu).length != R.rank ∧
      ¬ (firstNegIdx (dualWeightWith R posRoots.length nu) 0).isSome := by
    simpa [Bool.or_eq_true] using hbad
  have hdual_len : nuDual.length = R.rank := by rw [hdn]; simpa using hnb.1
  have hdual_fn : firstNegIdx nuDual 0 = none := by
    rw [hdn]; cases hfn : firstNegIdx (dualWeightWith R posRoots.length nu) 0 with
    | none => rfl | some _ => exfalso; exact hnb.2 (by simp [hfn])
  have hdual_dom : ∀ x ∈ nuDual, 0 ≤ x := firstNegIdx_none hdual_fn
  refine ⟨hdual_len, hdual_dom, ?_⟩
  let _ : FiniteDimensional K (SimpleHighestWeight b (wtOfDynkin M nu)) :=
    simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hnu_len hnu_dom)
  let _ : FiniteDimensional K (SimpleHighestWeight b (wtOfDynkin M nuDual)) :=
    simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hdual_len hdual_dom)
  have _ : LieModule.IsIrreducible K L (SimpleHighestWeight b (wtOfDynkin M nu)) :=
    simpleHighestWeight_isIrreducible b (wtOfDynkin M nu)
  have _ : LieModule.IsIrreducible K L (SimpleHighestWeight b (wtOfDynkin M nuDual)) :=
    simpleHighestWeight_isIrreducible b (wtOfDynkin M nuDual)
  have hrho_len : (vecNeg (List.replicate R.rank (1 : Int))).length = R.rank := by simp [vecNeg]
  have hexW : ∃ W target,
      reflectDomStrictCert R.cartan (posRoots.length + 1) (vecNeg (List.replicate R.rank 1)) [] = .dom W target ∧
      (((List.range R.rank).map (getRow R.cartan)).all fun r =>
        ((List.range R.rank).map (getRow R.cartan)).contains (applySimpleWord R.cartan W (vecNeg r))) = true ∧
      (applySimpleWord R.cartan W (vecNeg nu) == nuDual) = true := by
    cases hr : reflectDomStrictCert R.cartan (posRoots.length + 1) (vecNeg (List.replicate R.rank 1)) [] with
    | wall _ _ => rw [hr] at hcert'; cases hcert'
    | outOfFuel => rw [hr] at hcert'; cases hcert'
    | dom W target =>
      rw [hr] at hcert'; dsimp only at hcert'
      split_ifs at hcert' with hok
      obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hok
      exact ⟨W, target, rfl, h1, by simpa [hdn] using h2⟩
  obtain ⟨W, target, hr, hokRoots, hokNu⟩ := hexW
  have href := reflectDomStrictCert_refines M (fuel := posRoots.length + 1) hrho_len
  rw [hr] at href
  obtain ⟨_, hW, _, _⟩ := href
  let w₀ := simpleWord (rootSystem H) (wordRoots M W hW)
  have hneg_w0_nu : -(w₀ • wtOfDynkin M nu) = wtOfDynkin M nuDual := by
    have h1 : applySimpleWord R.cartan W (vecNeg nu) = nuDual := beq_iff_eq.mp hokNu
    have h2 := (applySimpleWord_refines M W hW (x := vecNeg nu) (by simp [vecNeg, hnu_len])).2
    rw [h1, wtOfDynkin_neg M hnu_len, smul_neg] at h2; exact h2.symm
  have hneg_w0_simple : ∀ α ∈ (rootSystem H).root '' b.support,
      -(w₀ • α) ∈ (rootSystem H).root '' b.support := by
    rintro _ ⟨r, hr', rfl⟩
    let i : Fin R.rank := M.idxEquiv.symm ⟨r, hr'⟩
    have hmem : getRow R.cartan i.1 ∈ (List.range R.rank).map (getRow R.cartan) :=
      List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩
    have hcont := List.all_eq_true.mp hokRoots (getRow R.cartan i.1) hmem
    obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hcont)
    have hj' : j < R.rank := List.mem_range.mp hj
    have h2 := (applySimpleWord_refines M W hW (x := vecNeg (getRow R.cartan i.1)) (by simp [vecNeg, M.row_len i])).2
    rw [← hjeq, wtOfDynkin_neg M (M.row_len i), wtOfDynkin_row M i, wtOfDynkin_row M ⟨j, hj'⟩, smul_neg] at h2
    have hri : (M.idxEquiv i).1 = r := congrArg Subtype.val (M.idxEquiv.apply_symm_apply ⟨r, hr'⟩)
    rw [hri] at h2
    exact ⟨(M.idxEquiv ⟨j, hj'⟩).1, (M.idxEquiv ⟨j, hj'⟩).2, h2⟩
  have hcone_pres : ∀ x ∈ AddSubmonoid.closure ((rootSystem H).root '' b.support),
      -(w₀ • x) ∈ AddSubmonoid.closure ((rootSystem H).root '' b.support) := fun x hx => by
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy => exact AddSubmonoid.subset_closure (hneg_w0_simple y hy)
    | zero => simp [zero_mem]
    | add y z _ _ ihy ihz => rw [smul_add, neg_add]; exact add_mem ihy ihz
  let V := SimpleHighestWeight b (wtOfDynkin M nu)
  let V' := Module.Dual K V
  have _ : LieModule.IsIrreducible K L V' := isIrreducible_dual (K := K) (L := L)
  obtain ⟨μ, v', hv'⟩ := unconditional_charZero_exists_highestWeightVector (M := V') b
  have hle1 : WeightLE b (wtOfDynkin M nuDual) μ := by
    refine formalChar_support_le_highestWeight b hv' (wtOfDynkin M nuDual) ?_
    rw [Finsupp.mem_support_iff, formalChar_dual_coeff, ← hneg_w0_nu, neg_neg, formalChar_apply]
    have hinv := finrank_genWeightSpace_weylGroup H (M := V) w₀ (wtOfDynkin M nu)
    rw [hinv, ← formalChar_apply]
    exact Finsupp.mem_support_iff.mp (formalChar_mem_support_highestWeight b (simpleGen_isHighestWeightVector b _))
  have hle2 : WeightLE b μ (wtOfDynkin M nuDual) := by
    have hμ_supp : w₀⁻¹ • (-μ) ∈ (formalChar H V).coeff.support := by
      rw [Finsupp.mem_support_iff, formalChar_apply]
      have hinv := finrank_genWeightSpace_weylGroup H (M := V) w₀⁻¹ (-μ)
      rw [hinv, ← formalChar_apply, ← formalChar_dual_coeff]
      exact Finsupp.mem_support_iff.mp (formalChar_mem_support_highestWeight b hv')
    have hcl := hcone_pres _ (formalChar_support_le_highestWeight b (simpleGen_isHighestWeightVector b _) _ hμ_supp)
    have hcalc : -(w₀ • (wtOfDynkin M nu - w₀⁻¹ • (-μ))) = wtOfDynkin M nuDual - μ := by
      rw [smul_sub, smul_inv_smul, neg_sub, sub_eq_add_neg, hneg_w0_nu]; abel
    rwa [hcalc] at hcl
  have hμ_eq : μ = wtOfDynkin M nuDual := (isPartialOrder_weightLE b).antisymm μ _ hle2 hle1
  have heqChar : formalChar H (SimpleHighestWeight b (wtOfDynkin M nuDual)) = formalChar H V' := by
    let e := equivOfIsHighestWeightVector b (simpleGen_isHighestWeightVector b (wtOfDynkin M nuDual)) (hμ_eq ▸ hv')
    ext γ; rw [formalChar_apply, formalChar_apply]
    let eH : SimpleHighestWeight b (wtOfDynkin M nuDual) →ₗ⁅K, H⁆ V' :=
      ⟨e.toLinearMap, fun {x m} => e.map_lie (x : L) m⟩
    let eH' : V' →ₗ⁅K, H⁆ SimpleHighestWeight b (wtOfDynkin M nuDual) :=
      ⟨e.symm.toLinearMap, fun {x m} => e.symm.map_lie (x : L) m⟩
    let eqγ : genWeightSpace (SimpleHighestWeight b (wtOfDynkin M nuDual)) γ ≃ₗ[K] genWeightSpace V' γ :=
      { toFun := fun u => ⟨eH u.1, map_genWeightSpace_le eH ⟨u.1, u.2, rfl⟩⟩
        invFun := fun u => ⟨eH' u.1, map_genWeightSpace_le eH' ⟨u.1, u.2, rfl⟩⟩
        left_inv := fun u => Subtype.ext (e.symm_apply_apply u.1)
        right_inv := fun u => Subtype.ext (e.apply_symm_apply u.1)
        map_add' := fun _ _ => Subtype.ext (map_add e _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul e _ _) }
    exact congrArg Nat.cast eqγ.finrank_eq
  intro γ; rw [heqChar, formalChar_dual_coeff, neg_neg]

end
end CoreRefinement
end EverythingIsALie.Foundations.Translators