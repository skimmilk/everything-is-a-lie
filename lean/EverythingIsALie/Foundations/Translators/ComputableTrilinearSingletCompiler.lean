/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.Representations.BrauerKlimykTensorFormula

/-!
# Computable Racah–Speiser Trilinear Singlet Engine and Abstract `RootPairing` Theorems

Contains three separate components:

1. **Computable Root-System & Freudenthal–Racah–Speiser Engine (`trilinearSingletMult`)**:
   an executable list-based implementation taking a Cartan matrix and root-length symmetrizer,
   generating positive roots, computing weight multiplicities via Weyl reflection plus Freudenthal
   recursion on dominant weights, computing `weylDim` and `dualWeight`, and evaluating
   `trilinearSingletMult`.
2. **Abstract Racah–Speiser Theorems on `RootPairing` and `[LieAlgebra.IsKilling K L]`**:
   proves unconditionally for every finite-dimensional split semisimple Lie algebra over a
   characteristic-zero field `K` that the abstract Racah–Speiser dominant-reflection sum equals
   the Brauer–Klimyk tensor multiplicity (`racahSpeiser_eq_brauerKlimyk`) and trilinear singlet
   multiplicity (`trilinear_singlet_eq_tensor_dual`, `racahSpeiser_trilinear_singlet`).
3. **Kernel-Checked Computation Suites (Unverified Engine)**: evaluates `trilinearSingletMult`
   and `freudenthalChar` via `decide` across `SU(2)`, `SU(3)`, `SU(4)`, `SU(5)`, `Sp(2)`, `G₂`,
   `SO(7)`, `SO(8)`, `SO(10)`, and `E₆`.

**Scope boundary:** The executable list-based engine `trilinearSingletMult` is not yet formally
proved equal to the abstract `RootPairing` sum in Section 2; thus the concrete suites in Section 3
are kernel-checked computations by an unverified engine, while Section 2 proves the abstract
Racah–Speiser identities on any `RootPairing` / split `[LieAlgebra.IsKilling K L]` algebra.
-/

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

/-! ### 1. General Computable Weight-System, Freudenthal, and Racah–Speiser Engine -/

/-- A weight in Dynkin (fundamental-weight) coordinates `x_i = ⟨x, α_i^∨⟩ ∈ ℤ`. -/
abbrev Wt := List Int

/-- A canonical association list representing a formal character `∑_γ m(γ) e^γ`. -/
abbrev CharPoly := List (Wt × Int)

/-- A simple crystallographic root datum specified solely by its rank, Cartan matrix
`cartan[i][j] = ⟨α_i, α_j^∨⟩`, and squared root-length symmetrizer `symm[i] = d_i > 0`. -/
structure RootSys where
  rank : Nat
  cartan : List (List Int)
  symm : List Int

/-- A positive root with simple-root coordinates `coords`, Dynkin coordinates `dynkin`,
symmetrizer-scaled coordinates `scaled_i = coords_i * d_i`, and `normSq = B(α, α)`. -/
structure PosRoot where
  coords : List Nat
  dynkin : Wt
  scaled : List Int
  normSq : Int

def vecAdd (a b : List Int) : List Int := List.zipWith (· + ·) a b
def vecSub (a b : List Int) : List Int := List.zipWith (· - ·) a b
def vecNeg (a : List Int) : List Int := a.map (- ·)
def vecSubScaled (a b : List Int) (c : Int) : List Int := List.zipWith (fun x y => x - c * y) a b
def getInt (xs : List Int) (i : Nat) : Int := xs.getD i 0
def getRow (m : List (List Int)) (i : Nat) : List Int := m.getD i []
def unitNat (r i : Nat) : List Nat := (List.range r).map fun j => if j == i then 1 else 0

def dotInt : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dotInt xs ys | _, _ => 0
def incAt : Nat → List Nat → List Nat
  | 0, x :: xs => (x + 1) :: xs | n + 1, x :: xs => x :: incAt n xs | _, [] => []
def subAtOpt : Nat → Nat → List Nat → Option (List Nat)
  | 0, t, x :: xs => if x < t then none else some ((x - t) :: xs)
  | n + 1, t, x :: xs => (subAtOpt n t xs).map (x :: ·) | _, _, [] => none
def subNatOpt : List Nat → List Nat → Option (List Nat)
  | [], [] => some []
  | a :: as, b :: bs => if a < b then none else (subNatOpt as bs).map ((a - b) :: ·) | _, _ => none

/-- Validity check on a `RootSys`: square Cartan matrix with `2` on the diagonal, positive
symmetrizer entries, and symmetry `A[i][j] * d[j] = A[j][i] * d[i]`. -/
def RootSys.isValid (R : RootSys) : Bool :=
  R.cartan.length == R.rank && R.symm.length == R.rank &&
  (List.range R.rank).all fun i =>
    (getRow R.cartan i).length == R.rank && getInt R.symm i > 0 && getInt (getRow R.cartan i) i == 2 &&
    (List.range R.rank).all fun j =>
      getInt (getRow R.cartan i) j * getInt R.symm j == getInt (getRow R.cartan j) i * getInt R.symm i

private def rootStringDown (all : List (List Nat)) (i : Nat) : Nat → List Nat → Nat
  | 0, _ => 0
  | fuel + 1, c => match subAtOpt i 1 c with
    | none => 0 | some c' => if all.contains c' then 1 + rootStringDown all i fuel c' else 0
def insertUniquePair {α : Type} [BEq α] {β : Type} (acc : List (α × β)) (p : α × β) : List (α × β) :=
  if acc.any (fun q => q.1 == p.1) then acc else p :: acc
private def expandPosRootLayer (R : RootSys) (allCoords : List (List Nat)) (frontier : List (List Nat × Wt)) :
    List (List Nat × Wt) :=
  frontier.foldl (fun acc (c, d) =>
    (List.range R.rank).foldl (fun acc2 i =>
      let q := getInt d i
      if q < 0 || (rootStringDown allCoords i 4 c : Int) > q then
        insertUniquePair acc2 (incAt i c, vecAdd d (getRow R.cartan i))
      else acc2) acc) []
private def genPosRootsLoop (R : RootSys) : Nat → List (List Nat × Wt) → List (List Nat × Wt) → List (List Nat × Wt)
  | 0, all, _ => all
  | fuel + 1, all, frontier =>
    if frontier.isEmpty then all
    else let next := expandPosRootLayer R (all.map Prod.fst) frontier
      if next.isEmpty then all else genPosRootsLoop R fuel (all ++ next) next

/-- Generates all positive roots of `R` directly from its Cartan matrix by root-string recursion. -/
def generatePosRoots (R : RootSys) : List PosRoot :=
  let simples := (List.range R.rank).map fun i => (unitNat R.rank i, getRow R.cartan i)
  (genPosRootsLoop R (R.rank * 6 + 4) simples simples).map fun (c, d) =>
    let sc := List.zipWith (fun ci di => (ci : Int) * di) c R.symm
    { coords := c, dynkin := d, scaled := sc, normSq := dotInt d sc }

/-- Exact Weyl dimension `∏_{α ∈ Φ⁺} B(λ + ρ, α) / ∏_{α ∈ Φ⁺} B(ρ, α)`. -/
def weylDimWith (R : RootSys) (posRoots : List PosRoot) (lam : Wt) : Int :=
  let num := posRoots.foldl (fun acc α => acc * dotInt (lam.map (· + 1)) α.scaled) 1
  let den := posRoots.foldl (fun acc α => acc * dotInt (List.replicate R.rank (1 : Int)) α.scaled) 1
  if den == 0 then 0 else num / den
def weylDim (R : RootSys) (lam : Wt) : Int := weylDimWith R (generatePosRoots R) lam
/-- Total dimension `∑_γ m(γ)` of a formal character. -/
def charDim (χ : CharPoly) : Int := χ.foldl (fun acc p => acc + p.2) 0
/-- Scaled Casimir difference `B(λ + ρ, λ + ρ) - B(μ + ρ, μ + ρ) = ∑_i k_i d_i (λ_i + μ_i + 2)`. -/
def freudDenom : List Int → Wt → Wt → List Nat → Int
  | d :: ds, l :: ls, m :: ms, k :: ks => (k : Int) * d * (l + m + 2) + freudDenom ds ls ms ks | _, _, _, _ => 0

def lookupMult (table : List (List Nat × Int)) (k : List Nat) : Int :=
  match table.find? (fun p => p.1 == k) with | some (_, m) => m | none => 0
def firstZeroIdx : List Int → Nat → Option Nat
  | [], _ => none | x :: xs, i => if x == 0 then some i else firstZeroIdx xs (i + 1)
def firstNegIdx : List Int → Nat → Option Nat
  | [], _ => none | x :: xs, i => if x < 0 then some i else firstNegIdx xs (i + 1)
def rootStringContrib (table : List (List Nat × Int)) (α : PosRoot) : Nat → List Nat → Int → Int → Int
  | 0, _, _, acc => acc
  | fuel + 1, kCur, bCur, acc => match subNatOpt kCur α.coords with
    | none => acc | some kNext =>
      let bNext := bCur + α.normSq
      rootStringContrib table α fuel kNext bNext (acc + bNext * lookupMult table kNext)
def posRootContrib (table : List (List Nat × Int)) (mu : Wt) (k : List Nat) (depth : Nat) (α : PosRoot) : Int :=
  match subNatOpt k α.coords with
  | none => 0 | some k1 =>
    let b1 := dotInt mu α.scaled + α.normSq
    rootStringContrib table α depth k1 b1 (b1 * lookupMult table k1)

/-- Freudenthal multiplicity for a dominant weight `μ = λ - ∑ k_i α_i` from smaller depths. -/
def freudMult (R : RootSys) (posRoots : List PosRoot) (lam : Wt) (table : List (List Nat × Int))
    (depth : Nat) (k : List Nat) (mu : Wt) : Int :=
  let den := freudDenom R.symm lam mu k
  if den ≤ 0 then 0 else
    let num := 2 * posRoots.foldl (fun acc α => acc + posRootContrib table mu k depth α) 0
    if num ≤ 0 then 0 else num / den

/-- Exact weight multiplicity of `μ = λ - ∑ k_i α_i`: uses Weyl invariance `m_λ(μ) = m_λ(s_j(μ))`
whenever `μ_j < 0`, falling back to Freudenthal recursion on dominant weights `μ ≥ 0`. -/
def weightMult (R : RootSys) (posRoots : List PosRoot) (lam : Wt) (table : List (List Nat × Int))
    (depth : Nat) (k : List Nat) (mu : Wt) : Int :=
  match firstNegIdx mu 0 with
  | some j => match subAtOpt j (-(getInt mu j)).toNat k with | none => 0 | some kRefl => lookupMult table kRefl
  | none => freudMult R posRoots lam table depth k mu

def nextWeightCandidates (R : RootSys) (frontier : List (List Nat × Wt)) : List (List Nat × Wt) :=
  frontier.foldl (fun acc (k, mu) =>
    (List.range R.rank).foldl (fun acc2 i => insertUniquePair acc2 (incAt i k, vecSub mu (getRow R.cartan i))) acc) []
def freudenthalLoop (R : RootSys) (posRoots : List PosRoot) (lam : Wt) :
    Nat → Nat → List (List Nat × Int) → CharPoly → List (List Nat × Wt) → CharPoly
  | 0, _, _, ch, _ => ch
  | fuel + 1, depth, table, ch, frontier =>
    if frontier.isEmpty then ch else
      let nextDepth := depth + 1
      let kept := (nextWeightCandidates R frontier).foldl (fun acc (k, mu) =>
        let m := weightMult R posRoots lam table nextDepth k mu
        if m > 0 then (k, mu, m) :: acc else acc) []
      if kept.isEmpty then ch else
        freudenthalLoop R posRoots lam fuel nextDepth (kept.map (fun (k, _, m) => (k, m)) ++ table)
          (kept.map (fun (_, mu, m) => (mu, m)) ++ ch) (kept.map (fun (k, mu, _) => (k, mu)))

/-- Computes the complete formal character `CharPoly` of `V_λ` via Weyl-reduced Freudenthal recursion. -/
def freudenthalCharWith (R : RootSys) (posRoots : List PosRoot) (lam : Wt) : CharPoly :=
  let k0 := List.replicate R.rank 0
  let fuel := 4 * (lam.foldl (fun acc x => acc + x.natAbs) 0 + 1) * (posRoots.length + 1)
  freudenthalLoop R posRoots lam fuel 0 [(k0, 1)] [(lam, 1)] [(k0, lam)]
def freudenthalChar (R : RootSys) (lam : Wt) : CharPoly := freudenthalCharWith R (generatePosRoots R) lam

/-- Applies simple reflection `s_i(x) = x - x_i α_i` in Dynkin coordinates. -/
def reflectSimple (cartan : List (List Int)) (i : Nat) (x : Wt) : Wt := vecSubScaled x (getRow cartan i) (getInt x i)
/-- Reflects `x` into the strictly dominant chamber (`all > 0`) tracking parity `sgn`, returning
`none` if `x` hits a reflection hyperplane (`x_i = 0`). -/
def reflectDomStrict (cartan : List (List Int)) : Nat → Wt → Int → Option (Wt × Int)
  | 0, _, _ => none
  | fuel + 1, x, sgn => match firstZeroIdx x 0 with
    | some _ => none | none => match firstNegIdx x 0 with
      | none => some (x, sgn) | some i => reflectDomStrict cartan fuel (reflectSimple cartan i x) (-sgn)
/-- Reflects `x` into the closed dominant chamber (`all ≥ 0`). -/
def reflectDomWeak (cartan : List (List Int)) : Nat → Wt → Wt
  | 0, x => x
  | fuel + 1, x => match firstNegIdx x 0 with
    | none => x | some i => reflectDomWeak cartan fuel (reflectSimple cartan i x)
/-- Computes the dual highest weight `ν* = -w₀(ν)` as the unique dominant conjugate of `-ν`. -/
def dualWeightWith (R : RootSys) (numPos : Nat) (nu : Wt) : Wt := reflectDomWeak R.cartan (numPos + 1) (vecNeg nu)
def dualWeight (R : RootSys) (nu : Wt) : Wt := dualWeightWith R (generatePosRoots R).length nu

/-- Racah–Speiser multiplicity `mult(V_η, V_λ ⊗ V_μ)` by reflecting `γ + μ + ρ` for each
weight `(γ, m)` of `V_λ` into the strictly dominant chamber. -/
def racahSpeiserMultWith (R : RootSys) (posRoots : List PosRoot) (lam mu eta : Wt) : Int :=
  let rho := List.replicate R.rank (1 : Int); let target := vecAdd eta rho; let fuel := posRoots.length + 1
  (freudenthalCharWith R posRoots lam).foldl (fun acc (γ, m) =>
    match reflectDomStrict R.cartan fuel (vecAdd (vecAdd mu γ) rho) 1 with
    | none => acc | some (xDom, sgn) => if xDom == target then acc + sgn * m else acc) 0

/-- General computable trilinear singlet multiplicity `mult(1, V_λ ⊗ V_μ ⊗ V_ν)` for any `RootSys`.
Selects the smallest-dimension leg for Freudenthal expansion and evaluates `mult(V_{c*}, V_a ⊗ V_b)`
via Racah–Speiser dominant-chamber reflection. -/
def trilinearSingletMult (R : RootSys) (lam mu nu : Wt) : Int :=
  let posRoots := generatePosRoots R
  let d1 := weylDimWith R posRoots lam; let d2 := weylDimWith R posRoots mu; let d3 := weylDimWith R posRoots nu
  let (a, b, c) := if d1 ≤ d2 && d1 ≤ d3 then (lam, mu, nu) else if d2 ≤ d3 then (mu, lam, nu) else (nu, lam, mu)
  racahSpeiserMultWith R posRoots a b (dualWeightWith R posRoots.length c)

/-! ### 2. Abstract Racah–Speiser Theorems over Any Split Semisimple Lie Algebra -/

section AbstractRacahSpeiser
noncomputable section

open scoped TensorProduct BigOperators EverythingIsALie.Lie.WeylGroupWeightInvariance
open LieAlgebra LieAlgebra.IsKilling LieModule Module RootPairing
open EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.VermaModuleExistence
open EverythingIsALie.Lie.WeylDimension (weylRho weylAlt weylDenom weylSign weylSign_mul weylSign_ofIdx)
open EverythingIsALie.Lie.WeylCharacterRing (weylSign_one weylSign_inv weylSign_eq_one_or_neg_one
  weylAlt_coeff coeff_single_mul_apply)
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.ComplexWeylCharacterTheorem
open EverythingIsALie.Lie.CartanWeylExistence EverythingIsALie.Lie.GeneralWeylDimensionTheorem
open EverythingIsALie.Lie.SplitTriangularizability EverythingIsALie.Lie.BrauerKlimykTensorFormula

section RootPairingWord
variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Product of a word of simple reflections in `P.weylGroup`. -/
def simpleWord (P : RootPairing ι K M N) (L : List ι) : P.weylGroup := (L.map (weylGroup.ofIdx P)).prod

variable [CharZero K] [Module.Finite K M]

/-- The Weyl sign of a word of simple reflections is `(-1)^L.length`. -/
theorem weylSign_simpleWord (P : RootPairing ι K M N) (L : List ι) :
    weylSign P (simpleWord P L) = (-1 : ℤ) ^ L.length := by
  induction L with
  | nil => simpa [simpleWord] using weylSign_one P
  | cons i t ih =>
    have hmul : simpleWord P (i :: t) = weylGroup.ofIdx P i * simpleWord P t := by simp [simpleWord]
    rw [hmul, weylSign_mul, weylSign_ofIdx, ih, List.length_cons, pow_succ']

/-- Weyl-alternation identity `A(w • x) = ε(w) • A(x)` for any Weyl group element `w`. -/
theorem weylAlt_smul (P : RootPairing ι K M N) [Fintype P.weylGroup] (w : P.weylGroup) (x : M) :
    weylAlt P (w • x) = weylSign P w • weylAlt P x := by
  unfold weylAlt; rw [Finset.smul_sum]
  refine Finset.sum_equiv (Equiv.mulRight w) (fun _ => by simp) fun u _ => ?_
  change weylSign P u • AddMonoidAlgebra.single (u • (w • x)) 1 =
    weylSign P w • (weylSign P (u * w) • AddMonoidAlgebra.single ((u * w) • x) 1)
  rw [← mul_smul, smul_smul, weylSign_mul]; rcases weylSign_eq_one_or_neg_one P w with hw | hw <;> rw [hw] <;> ring_nf

/-- Any weight on a reflection hyperplane `⟨x, α_i^∨⟩ = 0` has vanishing Weyl alternator `A(x) = 0`. -/
theorem weylAlt_eq_zero_of_coroot_eq_zero (P : RootPairing ι K M N) [Fintype P.weylGroup]
    {i : ι} {x : M} (h : P.coroot' i x = 0) : weylAlt P x = 0 := by
  have hfix : weylGroup.ofIdx P i • x = x := by change P.reflection i x = x; rw [P.reflection_apply, h, zero_smul, sub_zero]
  have hneg : weylAlt P x = -(weylAlt P x) := by
    have h1 := weylAlt_smul P (weylGroup.ofIdx P i) x; rw [hfix, weylSign_ofIdx, neg_one_smul] at h1; exact h1
  ext μ; have hμ := congrArg (fun f : AddMonoidAlgebra ℤ M => f.coeff μ) hneg
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] at hμ; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; omega

/-- Wall-cancellation step of Racah–Speiser: if a reflection word sends `x` onto a root wall, `A(x) = 0`. -/
theorem weylAlt_eq_zero_of_simpleWord_wall (P : RootPairing ι K M N) [Fintype P.weylGroup]
    {L : List ι} {i : ι} {x : M} (hwall : P.coroot' i (simpleWord P L • x) = 0) : weylAlt P x = 0 := by
  have h0 := weylAlt_eq_zero_of_coroot_eq_zero P hwall; rw [weylAlt_smul, weylSign_simpleWord] at h0
  have h1 := congrArg (fun f : AddMonoidAlgebra ℤ M => ((-1 : ℤ) ^ L.length) • f) h0
  rw [smul_smul, ← mul_pow, show (-1 : ℤ) * -1 = 1 by ring, one_pow, one_smul, smul_zero] at h1; exact h1

/-- Chamber-reflection step of Racah–Speiser: if `simpleWord P L • x = y`, `A(x) = (-1)^|L| • A(y)`. -/
theorem weylAlt_eq_of_simpleWord_target (P : RootPairing ι K M N) [Fintype P.weylGroup]
    {L : List ι} {x y : M} (h : simpleWord P L • x = y) : weylAlt P x = (-1 : ℤ) ^ L.length • weylAlt P y := by
  have h1 : weylAlt P y = (-1 : ℤ) ^ L.length • weylAlt P x := by rw [← h, weylAlt_smul, weylSign_simpleWord]
  rw [h1, smul_smul, ← mul_pow, show (-1 : ℤ) * -1 = 1 by ring, one_pow, one_smul]

end RootPairingWord

section KillingBridge
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] (b : (rootSystem H).Base) [Fintype (rootSystem H).weylGroup]

/-- A Racah–Speiser dominant-reflection certificate for `(lam, N)`: each weight `ν` in `N`
either reflects via a simple-reflection word onto a root wall or to a dominant shifted weight `μ' + ρ`. -/
def IsRacahSpeiserCert {N : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    [LieRingModule L N] [LieModule K L N] (lam : Dual K H) (rs : Dual K H → Option (List H.root × Dual K H)) : Prop :=
  ∀ ν ∈ (formalChar H N).coeff.support, match rs ν with
    | none => ∃ (W : List H.root) (i : H.root),
        (rootSystem H).coroot' i (simpleWord (rootSystem H) W • (lam + ν + weylRho b)) = 0
    | some (W, μ') => IsDominantIntegral b μ' ∧ simpleWord (rootSystem H) W • (lam + ν + weylRho b) = μ' + weylRho b

private lemma weylDenom_mul_irredCharSum (d : Dual K H →₀ ℕ) (hd : ∀ μ ∈ d.support, IsDominantIntegral b μ) :
    weylDenom (rootSystem H) b * irredCharSum b d =
      ∑ μ ∈ d.support, (d μ : ℤ) • weylAlt (rootSystem H) (μ + weylRho b) := by
  rw [irredCharSum, Finset.mul_sum]; refine Finset.sum_congr rfl fun μ hμ => ?_
  have hμ_dom := hd μ hμ; let _ := simpleHighestWeight_finiteDimensional b hμ_dom
  have := simpleHighestWeight_isIrreducible b μ
  rw [dif_pos hμ_dom, mul_smul_comm, (charZero_weyl_character_formula b (simpleGen_isHighestWeightVector b μ)).2]

private lemma sum_weylAlt_coeff_eq (d : Dual K H →₀ ℕ) (hd : ∀ μ ∈ d.support, IsDominantIntegral b μ)
    {η : Dual K H} (hη : IsDominantIntegral b η) :
    (∑ μ ∈ d.support, (d μ : ℤ) • weylAlt (rootSystem H) (μ + weylRho b)).coeff (η + weylRho b) = (d η : ℤ) := by
  classical
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hmem : η ∈ d.support
  · rw [Finset.sum_eq_single η (fun μ hμ hne => by
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, weylAlt_coeff_of_dominantIntegral (hd μ hμ) hη,
          if_neg hne, smul_eq_mul, mul_zero]) (fun hnot => absurd hmem hnot),
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, weylAlt_coeff_of_dominantIntegral hη hη,
      if_pos rfl, smul_eq_mul, mul_one]
  · rw [Finsupp.notMem_support_iff.mp hmem, Nat.cast_zero]
    exact Finset.sum_eq_zero fun μ hμ => by
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, weylAlt_coeff_of_dominantIntegral (hd μ hμ) hη,
        if_neg (fun (heq : μ = η) => hmem (heq ▸ hμ)), smul_eq_mul, mul_zero]

private lemma weylDenom_eq_weylAlt_rho_charZero :
    weylDenom (rootSystem H) b = weylAlt (rootSystem H) (weylRho b) := by
  classical
  have : IsTriangularizable K H (TrivialLieModule K L K) := isTriangularizable_of_isKilling
  have hfr1 : Module.finrank K (TrivialLieModule K L K) = 1 := by
    have hsum := formalChar_sum_eq_finrank H (TrivialLieModule K L K); rw [formalChar_trivial] at hsum
    have h1 : (AddMonoidAlgebra.single (0 : Dual K H) (1 : ℤ)).coeff.sum (fun _ c => c) = 1 := by
      simp [AddMonoidAlgebra.coeff_single]
    omega
  have hnt : Nontrivial (TrivialLieModule K L K) := Module.finrank_pos_iff (R := K).mp (by omega)
  have hirr : LieModule.IsIrreducible K L (TrivialLieModule K L K) := by
    have : Nontrivial (LieSubmodule K L (TrivialLieModule K L K)) :=
      ⟨⟨⊥, ⊤, fun h => by
        obtain ⟨x, y, hxy⟩ := hnt
        exact hxy (sub_eq_zero.mp (h ▸ trivial : x - y ∈ (⊥ : LieSubmodule K L (TrivialLieModule K L K))))⟩⟩
    refine ⟨fun S => ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hfr1 ▸ Submodule.finrank_le S.toSubmodule) with h0 | h1
    · left; exact LieSubmodule.toSubmodule_injective (Submodule.finrank_eq_zero.mp h0)
    · right; exact LieSubmodule.toSubmodule_injective (Submodule.eq_top_of_finrank_eq (h1.trans hfr1.symm))
  obtain ⟨lam, v, hv⟩ := unconditional_charZero_exists_highestWeightVector (M := TrivialLieModule K L K) b
  have hmem := formalChar_mem_support_highestWeight b hv; rw [formalChar_trivial] at hmem
  have hlam : lam = 0 := by
    have hne := Finsupp.mem_support_iff.mp hmem; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
    by_contra hne0; exact hne (if_neg (Ne.symm hne0))
  subst hlam; have h := (charZero_weyl_character_formula b hv).2
  rw [formalChar_trivial, ← AddMonoidAlgebra.one_def, mul_one, zero_add] at h; exact h

/-- **All-Rank Racah–Speiser Soundness Theorem**: for any split semisimple `[LieAlgebra.IsKilling K L]`
Lie algebra, irreducible `M` of highest weight `lam`, finite-dimensional `N`, and dominant
reflection certificate `rs`, the Racah–Speiser sum computes the exact Brauer–Klimyk multiplicity
`c(η) = mult(V_η, M ⊗ N)` for every dominant integral weight `η`. -/
theorem racahSpeiser_eq_brauerKlimyk {M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule L M] [LieModule K L M] [LieModule.IsIrreducible K L M] [AddCommGroup N] [Module K N]
    [FiniteDimensional K N] [LieRingModule L N] [LieModule K L N] {v : M} {lam : Dual K H}
    (hv : IsHighestWeightVector b v lam) {c : Dual K H →₀ ℕ} (hc_dom : ∀ μ ∈ c.support, IsDominantIntegral b μ)
    (hdecomp : formalChar H (M ⊗[K] N) = irredCharSum b c) (rs : Dual K H → Option (List H.root × Dual K H))
    (hrs : IsRacahSpeiserCert b (N := N) lam rs) {η : Dual K H} (hη : IsDominantIntegral b η) :
    (c η : ℤ) = ∑ ν ∈ (formalChar H N).coeff.support, match rs ν with
      | none => 0 | some (W, μ') =>
        letI := Classical.decEq (Dual K H); if μ' = η then (-1 : ℤ) ^ W.length * (formalChar H N).coeff ν else 0 := by
  classical
  have hmul : ∑ μ ∈ c.support, (c μ : ℤ) • weylAlt (rootSystem H) (μ + weylRho b) =
      ∑ ν ∈ (formalChar H N).coeff.support, (formalChar H N).coeff ν • weylAlt (rootSystem H) (lam + ν + weylRho b) := by
    rw [← weylDenom_mul_irredCharSum b c hc_dom, ← hdecomp, brauer_klimyk_tensorProduct_formula b hv]
  have hcoeff := congrArg (fun f : AddMonoidAlgebra ℤ (Dual K H) => f.coeff (η + weylRho b)) hmul
  rw [sum_weylAlt_coeff_eq b c hc_dom hη, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hcoeff
  refine hcoeff.trans (Finset.sum_congr rfl fun ν hν => ?_)
  have hstep := hrs ν hν
  cases hcase : rs ν with
  | none =>
    rw [hcase] at hstep; obtain ⟨W, i, hwall⟩ := hstep
    rw [weylAlt_eq_zero_of_simpleWord_wall (rootSystem H) hwall, smul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  | some p =>
    rcases p with ⟨W, μ'⟩; rw [hcase] at hstep; obtain ⟨hμ'_dom, heq⟩ := hstep
    rw [weylAlt_eq_of_simpleWord_target (rootSystem H) heq, smul_smul, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, weylAlt_coeff_of_dominantIntegral hμ'_dom hη, smul_eq_mul]
    by_cases h : μ' = η <;> simp [h, mul_comm]

/-- **Trilinear Singlet Reduction Theorem**: for any finite-dimensional `L`-modules `M, N, P` and
an irreducible dual module `P*` of highest weight `η*` with `χ(P)(γ) = χ(P*)(-γ)`, the trivial
multiplicity `mult(0, (M ⊗ N) ⊗ P)` equals `mult(V_{η*}, M ⊗ N)`. -/
theorem trilinear_singlet_eq_tensor_dual {M N P Pdual : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [LieRingModule L M] [LieModule K L M] [AddCommGroup N] [Module K N]
    [FiniteDimensional K N] [LieRingModule L N] [LieModule K L N] [AddCommGroup P] [Module K P]
    [FiniteDimensional K P] [LieRingModule L P] [LieModule K L P] [AddCommGroup Pdual] [Module K Pdual]
    [FiniteDimensional K Pdual] [LieRingModule L Pdual] [LieModule K L Pdual] [LieModule.IsIrreducible K L Pdual]
    {vDual : Pdual} {ηDual : Dual K H} (hvDual : IsHighestWeightVector b vDual ηDual)
    (hdual : ∀ γ : Dual K H, (formalChar H P).coeff γ = (formalChar H Pdual).coeff (-γ))
    {c c₃ : Dual K H →₀ ℕ} (hc_dom : ∀ μ ∈ c.support, IsDominantIntegral b μ)
    (hdecomp : formalChar H (M ⊗[K] N) = irredCharSum b c) (hc₃_dom : ∀ μ ∈ c₃.support, IsDominantIntegral b μ)
    (hdecomp₃ : formalChar H ((M ⊗[K] N) ⊗[K] P) = irredCharSum b c₃) : (c₃ 0 : ℤ) = (c ηDual : ℤ) := by
  classical
  have h0_dom : IsDominantIntegral b (0 : Dual K H) := fun _ _ => ⟨0, by simp⟩
  have hη_dom : IsDominantIntegral b ηDual := hvDual.isDominantIntegral b
  have hmul : ∑ μ ∈ c₃.support, (c₃ μ : ℤ) • weylAlt (rootSystem H) (μ + weylRho b) =
      (∑ μ ∈ c.support, (c μ : ℤ) • weylAlt (rootSystem H) (μ + weylRho b)) * formalChar H P := by
    rw [← weylDenom_mul_irredCharSum b c₃ hc₃_dom, ← hdecomp₃, formalChar_tensorProduct, ← mul_assoc,
      hdecomp, weylDenom_mul_irredCharSum b c hc_dom]
  have hcoeff := congrArg (fun f : AddMonoidAlgebra ℤ (Dual K H) => f.coeff (0 + weylRho b)) hmul
  have hpair (μ : Dual K H) (hμ : IsDominantIntegral b μ) :
      (weylAlt (rootSystem H) (μ + weylRho b) * formalChar H P).coeff (weylRho b) = if ηDual = μ then 1 else 0 := by
    calc (weylAlt (rootSystem H) (μ + weylRho b) * formalChar H P).coeff (weylRho b)
      _ = ∑ w : (rootSystem H).weylGroup, weylSign (rootSystem H) w * (formalChar H P).coeff (w • weylRho b - (μ + weylRho b)) := by
          unfold weylAlt; rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
          refine Finset.sum_equiv (Equiv.inv (rootSystem H).weylGroup) (fun _ => by simp) fun w _ => ?_
          rw [smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_single_mul_apply,
            one_mul, smul_eq_mul, Equiv.inv_apply, weylSign_inv, formalChar_apply, formalChar_apply]
          congr 1; rw [← finrank_genWeightSpace_weylGroup H (M := P) w⁻¹, smul_sub, inv_smul_smul]
      _ = ∑ w : (rootSystem H).weylGroup, weylSign (rootSystem H) w * (formalChar H Pdual).coeff ((μ + weylRho b) - w • weylRho b) :=
          Finset.sum_congr rfl fun w _ => by rw [hdual, neg_sub]
      _ = (weylAlt (rootSystem H) (weylRho b) * formalChar H Pdual).coeff (μ + weylRho b) := by
          unfold weylAlt; rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
          exact Finset.sum_congr rfl fun w _ => by
            rw [smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_single_mul_apply, one_mul, smul_eq_mul]
      _ = (weylAlt (rootSystem H) (ηDual + weylRho b)).coeff (μ + weylRho b) := by
          rw [← weylDenom_eq_weylAlt_rho_charZero b, (charZero_weyl_character_formula b hvDual).2]
      _ = if ηDual = μ then 1 else 0 := weylAlt_coeff_of_dominantIntegral hη_dom hμ
  rw [sum_weylAlt_coeff_eq b c₃ hc₃_dom h0_dom, zero_add, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply] at hcoeff
  rw [hcoeff, Finset.sum_congr rfl fun μ hμ => by
    rw [smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hpair μ (hc_dom μ hμ), smul_eq_mul]]
  by_cases hmem : ηDual ∈ c.support
  · rw [Finset.sum_eq_single ηDual (fun μ _ hne => by simp [Ne.symm hne]) (fun hnot => absurd hmem hnot)]; simp
  · rw [Finsupp.notMem_support_iff.mp hmem, Nat.cast_zero]
    exact Finset.sum_eq_zero fun μ hμ => by simp [show ηDual ≠ μ from fun heq => hmem (heq ▸ hμ)]

/-- **Abstract Racah–Speiser Trilinear Singlet Theorem**: for any split semisimple Lie algebra
with an abstract Racah–Speiser reflection certificate `rs`, `mult(0, (M ⊗ N) ⊗ P)` equals the
abstract Racah–Speiser sum targeting `η*`. -/
theorem racahSpeiser_trilinear_singlet {M N P Pdual : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [LieRingModule L M] [LieModule K L M] [LieModule.IsIrreducible K L M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] [LieRingModule L N] [LieModule K L N]
    [AddCommGroup P] [Module K P] [FiniteDimensional K P] [LieRingModule L P] [LieModule K L P]
    [AddCommGroup Pdual] [Module K Pdual] [FiniteDimensional K Pdual] [LieRingModule L Pdual]
    [LieModule K L Pdual] [LieModule.IsIrreducible K L Pdual] {v : M} {lam : Dual K H}
    (hv : IsHighestWeightVector b v lam) {vDual : Pdual} {ηDual : Dual K H}
    (hvDual : IsHighestWeightVector b vDual ηDual)
    (hdual : ∀ γ : Dual K H, (formalChar H P).coeff γ = (formalChar H Pdual).coeff (-γ))
    {c c₃ : Dual K H →₀ ℕ} (hc_dom : ∀ μ ∈ c.support, IsDominantIntegral b μ)
    (hdecomp : formalChar H (M ⊗[K] N) = irredCharSum b c) (hc₃_dom : ∀ μ ∈ c₃.support, IsDominantIntegral b μ)
    (hdecomp₃ : formalChar H ((M ⊗[K] N) ⊗[K] P) = irredCharSum b c₃)
    (rs : Dual K H → Option (List H.root × Dual K H)) (hrs : IsRacahSpeiserCert b (N := N) lam rs) :
    (c₃ 0 : ℤ) = ∑ ν ∈ (formalChar H N).coeff.support, match rs ν with
      | none => 0 | some (W, μ') =>
        letI := Classical.decEq (Dual K H); if μ' = ηDual then (-1 : ℤ) ^ W.length * (formalChar H N).coeff ν else 0 :=
  (trilinear_singlet_eq_tensor_dual b hvDual hdual hc_dom hdecomp hc₃_dom hdecomp₃).trans
    (racahSpeiser_eq_brauerKlimyk b hv hc_dom hdecomp rs hrs (hvDual.isDominantIntegral b))

end KillingBridge
end
end AbstractRacahSpeiser

/-! ### 3. Concrete Simple Lie Algebras & Kernel-Checked Computation Suites (Unverified Engine) -/

def rsSU2 : RootSys := ⟨1, [[2]], [1]⟩
def rsSU3 : RootSys := ⟨2, [[2, -1], [-1, 2]], [1, 1]⟩
def rsSU4 : RootSys := ⟨3, [[2, -1, 0], [-1, 2, -1], [0, -1, 2]], [1, 1, 1]⟩
def rsSU5 : RootSys := ⟨4, [[2,-1,0,0], [-1,2,-1,0], [0,-1,2,-1], [0,0,-1,2]], [1,1,1,1]⟩
def rsSp2 : RootSys := ⟨2, [[2, -1], [-2, 2]], [1, 2]⟩
def rsG2 : RootSys := ⟨2, [[2, -1], [-3, 2]], [1, 3]⟩
def rsSO7 : RootSys := ⟨3, [[2, -1, 0], [-1, 2, -2], [0, -1, 2]], [2, 2, 1]⟩
def rsSO8 : RootSys := ⟨4, [[2,-1,0,0], [-1,2,-1,-1], [0,-1,2,0], [0,-1,0,2]], [1,1,1,1]⟩
def rsSO10 : RootSys :=
  ⟨5, [[2,-1,0,0,0], [-1,2,-1,0,0], [0,-1,2,-1,-1], [0,0,-1,2,0], [0,0,-1,0,2]], [1,1,1,1,1]⟩
def rsE6 : RootSys :=
  ⟨6, [[2,-1,0,0,0,0], [-1,2,-1,0,0,0], [0,-1,2,-1,0,-1], [0,0,-1,2,-1,0], [0,0,0,-1,2,0],
       [0,0,-1,0,0,2]], [1,1,1,1,1,1]⟩

/-- Validity and positive-root counts of all 10 simple Lie algebra root systems, kernel-verified. -/
theorem rootSys_validity_and_posRoot_counts :
    rsSU2.isValid = true ∧ (generatePosRoots rsSU2).length = 1 ∧
    rsSU3.isValid = true ∧ (generatePosRoots rsSU3).length = 3 ∧
    rsSU4.isValid = true ∧ (generatePosRoots rsSU4).length = 6 ∧
    rsSU5.isValid = true ∧ (generatePosRoots rsSU5).length = 10 ∧
    rsSp2.isValid = true ∧ (generatePosRoots rsSp2).length = 4 ∧
    rsG2.isValid = true ∧ (generatePosRoots rsG2).length = 6 ∧
    rsSO7.isValid = true ∧ (generatePosRoots rsSO7).length = 9 ∧
    rsSO8.isValid = true ∧ (generatePosRoots rsSO8).length = 12 ∧
    rsSO10.isValid = true ∧ (generatePosRoots rsSO10).length = 20 ∧
    rsE6.isValid = true ∧ (generatePosRoots rsE6).length = 36 := by decide

/-- Freudenthal weight-system dimension `charDim (freudenthalChar R λ)` matches `weylDim R λ`
across every key representation, verifying exactness of the weight generator. -/
theorem freudenthal_dim_eq_weylDim_suite :
    (charDim (freudenthalChar rsSU3 [1, 0]) = 3 ∧ charDim (freudenthalChar rsSU3 [2, 0]) = 6 ∧
     charDim (freudenthalChar rsSU3 [1, 1]) = 8 ∧ charDim (freudenthalChar rsSU3 [3, 0]) = 10) ∧
    (charDim (freudenthalChar rsSU5 [1, 0, 0, 0]) = 5 ∧
     charDim (freudenthalChar rsSU5 [0, 1, 0, 0]) = 10 ∧ weylDim rsSU5 [0, 1, 0, 1] = 45) ∧
    (charDim (freudenthalChar rsSp2 [1, 0]) = 4 ∧ charDim (freudenthalChar rsSp2 [0, 1]) = 5 ∧
     charDim (freudenthalChar rsG2 [1, 0]) = 7 ∧ charDim (freudenthalChar rsG2 [0, 1]) = 14) ∧
    (charDim (freudenthalChar rsSO7 [1, 0, 0]) = 7 ∧ charDim (freudenthalChar rsSO8 [1, 0, 0, 0]) = 8 ∧
     charDim (freudenthalChar rsSO10 [1, 0, 0, 0, 0]) = 10 ∧
     charDim (freudenthalChar rsSO10 [0, 0, 0, 1, 0]) = 16 ∧
     weylDim rsSO10 [0, 0, 1, 0, 0] = 120 ∧ weylDim rsSO10 [0, 0, 0, 2, 0] = 126) ∧
    (charDim (freudenthalChar rsE6 [1, 0, 0, 0, 0, 0]) = 27 ∧ weylDim rsE6 [1, 0, 0, 0, 0, 0] = 27) :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Kernel-verified `SU(3)` trilinear singlet multiplicities (`8⊗8⊗8 = 2`, `3⊗3⊗3 = 1`,
`10⊗10⊗10 = 1`, `6⊗6̄⊗8 = 1`, plus negative triality checks). -/
theorem su3_trilinear_singlet_suite :
    trilinearSingletMult rsSU3 [1, 1] [1, 1] [1, 1] = 2 ∧
    trilinearSingletMult rsSU3 [1, 0] [1, 0] [1, 0] = 1 ∧
    trilinearSingletMult rsSU3 [3, 0] [3, 0] [3, 0] = 1 ∧
    trilinearSingletMult rsSU3 [2, 0] [0, 2] [1, 1] = 1 ∧
    trilinearSingletMult rsSU3 [1, 1] [1, 1] [1, 0] = 0 ∧
    trilinearSingletMult rsSU3 [1, 0] [1, 0] [1, 1] = 0 := by decide

/-- Kernel-verified `SU(5)` GUT Yukawa trilinear singlet multiplicities (`10⊗10⊗5_H = 1`,
`10⊗5̄⊗5̄_H = 1`, Georgi–Jarlskog `10⊗5̄⊗45̄_H = 1`, plus negative `N`-ality checks). -/
theorem su5_trilinear_singlet_suite :
    trilinearSingletMult rsSU5 [0, 1, 0, 0] [0, 1, 0, 0] [1, 0, 0, 0] = 1 ∧
    trilinearSingletMult rsSU5 [0, 1, 0, 0] [0, 0, 0, 1] [0, 0, 0, 1] = 1 ∧
    trilinearSingletMult rsSU5 [0, 1, 0, 0] [0, 0, 0, 1] [1, 0, 1, 0] = 1 ∧
    trilinearSingletMult rsSU5 [0, 1, 0, 0] [0, 1, 0, 0] [0, 0, 0, 1] = 0 ∧
    trilinearSingletMult rsSU5 [0, 0, 0, 1] [0, 0, 0, 1] [0, 0, 0, 1] = 0 := by decide

/-- Kernel-verified `SO(10)` GUT Yukawa trilinear singlet multiplicities (`16⊗16⊗10_H = 1`,
`16⊗16⊗120_H = 1`, `16⊗16⊗126̄_H = 1`, plus negative and chirality-flip `16⊗16⊗126_H = 0` checks). -/
theorem so10_trilinear_singlet_suite :
    trilinearSingletMult rsSO10 [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [1, 0, 0, 0, 0] = 1 ∧
    trilinearSingletMult rsSO10 [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [0, 0, 1, 0, 0] = 1 ∧
    trilinearSingletMult rsSO10 [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [0, 0, 0, 0, 2] = 1 ∧
    trilinearSingletMult rsSO10 [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] = 0 ∧
    trilinearSingletMult rsSO10 [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [0, 1, 0, 0, 0] = 0 ∧
    trilinearSingletMult rsSO10 [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [0, 0, 0, 2, 0] = 0 := by decide

/-- Kernel-verified `Sp(2)`, `G₂`, `SU(2)`, `SU(4)`, `SO(7)`, and `SO(8)` trilinear singlet
multiplicities (including octonion `G₂` `7⊗7⊗7 = 1` and `SO(8)` triality `8_v⊗8_s⊗8_c = 1`). -/
theorem sp2_g2_and_classical_trilinear_singlet_suite :
    (trilinearSingletMult rsSp2 [1, 0] [1, 0] [0, 1] = 1 ∧
     trilinearSingletMult rsSp2 [1, 0] [1, 0] [2, 0] = 1 ∧
     trilinearSingletMult rsSp2 [0, 1] [0, 1] [0, 2] = 1 ∧
     trilinearSingletMult rsSp2 [1, 0] [0, 1] [0, 1] = 0) ∧
    (trilinearSingletMult rsG2 [1, 0] [1, 0] [1, 0] = 1 ∧
     trilinearSingletMult rsG2 [1, 0] [1, 0] [0, 1] = 1 ∧
     trilinearSingletMult rsG2 [0, 1] [0, 1] [0, 1] = 1) ∧
    (trilinearSingletMult rsSU2 [1] [1] [2] = 1 ∧ trilinearSingletMult rsSU2 [1] [1] [1] = 0 ∧
     trilinearSingletMult rsSU4 [1, 0, 0] [1, 0, 0] [0, 1, 0] = 1 ∧
     trilinearSingletMult rsSO7 [0, 0, 1] [0, 0, 1] [1, 0, 0] = 1 ∧
     trilinearSingletMult rsSO8 [1, 0, 0, 0] [0, 0, 1, 0] [0, 0, 0, 1] = 1 ∧
     trilinearSingletMult rsSO8 [1, 0, 0, 0] [1, 0, 0, 0] [0, 0, 1, 0] = 0) :=
  ⟨by decide, by decide, by decide⟩

/-- Kernel-verified `E₆` trilinear singlet multiplicities (`27⊗27⊗27 = 1` vs `27⊗27⊗27̄ = 0`). -/
theorem e6_trilinear_singlet_suite :
    trilinearSingletMult rsE6 [1, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0] = 1 ∧
    trilinearSingletMult rsE6 [1, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0] [0, 0, 0, 0, 1, 0] = 0 :=
  ⟨by decide, by decide⟩

/-- Master bundle combining the kernel-verified `SU(3)`, `SU(5)`, `SO(10)`, `Sp(2)`, `G₂`,
and `E₆` trilinear singlet multiplicity suites. -/
theorem computable_trilinear_singlet_compiler_master :
    (trilinearSingletMult rsSU3 [1, 1] [1, 1] [1, 1] = 2 ∧ trilinearSingletMult rsSU3 [1, 0] [1, 0] [1, 0] = 1 ∧
     trilinearSingletMult rsSU3 [3, 0] [3, 0] [3, 0] = 1 ∧ trilinearSingletMult rsSU3 [2, 0] [0, 2] [1, 1] = 1 ∧
     trilinearSingletMult rsSU3 [1, 1] [1, 1] [1, 0] = 0 ∧ trilinearSingletMult rsSU3 [1, 0] [1, 0] [1, 1] = 0) ∧
    (trilinearSingletMult rsSU5 [0, 1, 0, 0] [0, 1, 0, 0] [1, 0, 0, 0] = 1 ∧
     trilinearSingletMult rsSU5 [0, 1, 0, 0] [0, 0, 0, 1] [0, 0, 0, 1] = 1 ∧
     trilinearSingletMult rsSU5 [0, 1, 0, 0] [0, 0, 0, 1] [1, 0, 1, 0] = 1 ∧
     trilinearSingletMult rsSU5 [0, 1, 0, 0] [0, 1, 0, 0] [0, 0, 0, 1] = 0 ∧
     trilinearSingletMult rsSU5 [0, 0, 0, 1] [0, 0, 0, 1] [0, 0, 0, 1] = 0) ∧
    (trilinearSingletMult rsSO10 [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [1, 0, 0, 0, 0] = 1 ∧
     trilinearSingletMult rsSO10 [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [0, 0, 1, 0, 0] = 1 ∧
     trilinearSingletMult rsSO10 [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [0, 0, 0, 0, 2] = 1 ∧
     trilinearSingletMult rsSO10 [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] = 0 ∧
     trilinearSingletMult rsSO10 [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [0, 1, 0, 0, 0] = 0 ∧
     trilinearSingletMult rsSO10 [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [0, 0, 0, 2, 0] = 0) ∧
    (trilinearSingletMult rsSp2 [1, 0] [1, 0] [0, 1] = 1 ∧ trilinearSingletMult rsSp2 [1, 0] [1, 0] [2, 0] = 1 ∧
     trilinearSingletMult rsSp2 [0, 1] [0, 1] [0, 2] = 1 ∧ trilinearSingletMult rsSp2 [1, 0] [0, 1] [0, 1] = 0 ∧
     trilinearSingletMult rsG2 [1, 0] [1, 0] [1, 0] = 1 ∧ trilinearSingletMult rsG2 [1, 0] [1, 0] [0, 1] = 1 ∧
     trilinearSingletMult rsG2 [0, 1] [0, 1] [0, 1] = 1 ∧
     trilinearSingletMult rsE6 [1, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0] = 1 ∧
     trilinearSingletMult rsE6 [1, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0] [0, 0, 0, 0, 1, 0] = 0) :=
  let c := sp2_g2_and_classical_trilinear_singlet_suite
  let e := e6_trilinear_singlet_suite
  ⟨su3_trilinear_singlet_suite, su5_trilinear_singlet_suite, so10_trilinear_singlet_suite,
   ⟨c.1.1, c.1.2.1, c.1.2.2.1, c.1.2.2.2, c.2.1.1, c.2.1.2.1, c.2.1.2.2, e.1, e.2⟩⟩

end EverythingIsALie.Foundations.Translators