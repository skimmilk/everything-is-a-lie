/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Order.RelClasses
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.ZeemanComparison

/-!
# Graded-Commutative `𝔽₂`-Algebras, Simple Systems, and the Koszul Model Spectral Sequence

Core algebraic infrastructure for Borel's Transgression Theorem over `𝔽₂`:

1. **Graded-commutative `𝔽₂`-algebras (`GradedCommMod2Alg`):** homogeneous commutative monoid
   `Homog B`, weighted polynomial modules `PolyDeg I w p` (`polyEval`, `polyEval_mul`), exterior
   modules `ExtDeg I d q` (`extEvalLin`), `SimpleSystemOfGenerators`, and `tensorAlgMul`.
2. **Koszul model spectral sequence (`koszulSpecSeq`):** first-quadrant mod-2 spectral sequence
   with `E_r^{p, q} = 𝔽₂[y_i : r ≤ d_i + 1]_p ⊗ Λ(x_i : r ≤ d_i + 1)_q`, Koszul differential
   `koszulDiff`, explicit contracting homotopy `koszulHomotopy` proving
   `koszulSuccEquiv : E_{r+1} ≃ₗ H(E_r, d_r)`, finite stabilization `koszulStabilize`, and
   multiplicative `E_2` tensor splitting `koszulE2Equiv`.
-/

noncomputable section

universe u v

namespace SymmetryPhysics.Topology.GeometricBordism.BorelSS

open FilteredDGASS
open scoped BigOperators TensorProduct

/-! ### 1. Graded-Commutative `𝔽₂`-Algebras, Polynomials, and Simple Systems -/

/-- A graded-commutative associative unital `𝔽₂`-algebra. -/
structure GradedCommMod2Alg where
  A : ℕ → Type u
  [instAdd : ∀ n, AddCommGroup (A n)]
  [instMod : ∀ n, Module (ZMod 2) (A n)]
  one : A 0
  mul : ∀ {m n}, A m →ₗ[ZMod 2] A n →ₗ[ZMod 2] A (m + n)
  one_mul : ∀ {n} (x : A n), degCast (Nat.zero_add n) (mul one x) = x
  mul_one : ∀ {n} (x : A n), mul x one = x
  mul_assoc : ∀ {k m n} (x : A k) (y : A m) (z : A n),
    degCast (Nat.add_assoc k m n) (mul (mul x y) z) = mul x (mul y z)
  mul_comm : ∀ {m n} (x : A m) (y : A n), degCast (Nat.add_comm m n) (mul x y) = mul y x

attribute [instance] GradedCommMod2Alg.instAdd GradedCommMod2Alg.instMod

private lemma heq_of_degCast {A : ℕ → Type u} {m n : ℕ} (h : m = n) (x : A m) : HEq x (degCast h x) := by subst h; rfl

namespace GradedCommMod2Alg

/-- Homogeneous elements `Σ n, B.A n` form a commutative monoid under `B.mul`. -/
abbrev Homog (B : GradedCommMod2Alg.{u}) : Type u := Σ n, B.A n

instance instCommMonoidHomog (B : GradedCommMod2Alg.{u}) : CommMonoid (Homog B) where
  one := ⟨0, B.one⟩
  mul x y := ⟨x.1 + y.1, B.mul x.2 y.2⟩
  one_mul x := Sigma.ext (Nat.zero_add x.1) ((heq_of_degCast _ _).trans (heq_of_eq (B.one_mul x.2)))
  mul_one x := Sigma.ext (Nat.add_zero x.1) (heq_of_eq (B.mul_one x.2))
  mul_assoc x y z := Sigma.ext (Nat.add_assoc x.1 y.1 z.1) ((heq_of_degCast _ _).trans (heq_of_eq (B.mul_assoc x.2 y.2 z.2)))
  mul_comm x y := Sigma.ext (Nat.add_comm x.1 y.1) ((heq_of_degCast _ _).trans (heq_of_eq (B.mul_comm x.2 y.2)))

lemma homog_pow_fst (B : GradedCommMod2Alg.{u}) (x : Homog B) (k : ℕ) : (x ^ k).1 = k * x.1 := by
  induction k with | zero => simp; rfl | succ k ih => rw [pow_succ, show (x ^ k * x).1 = (x ^ k).1 + x.1 from rfl, ih]; ring

lemma homog_finsetProd_fst {ι : Type*} (B : GradedCommMod2Alg.{u}) (s : Finset ι) (f : ι → Homog B) :
    (∏ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha]; exact congrArg ((f a).1 + ·) ih

/-- Homogeneous monomial evaluation `∏_i y_i^{α i}` in `Homog B`. -/
def monoEval {I : Type u} (B : GradedCommMod2Alg.{v}) (w : I → ℕ) (y : ∀ i, B.A (w i)) (α : I →₀ ℕ) : Homog B :=
  α.prod fun i k => (⟨w i, y i⟩ : Homog B) ^ k

lemma monoEval_fst {I : Type u} (B : GradedCommMod2Alg.{v}) (w : I → ℕ) (y : ∀ i, B.A (w i)) (α : I →₀ ℕ) :
    (monoEval B w y α).1 = α.sum fun i k => k * w i := by
  unfold monoEval Finsupp.prod Finsupp.sum
  rw [homog_finsetProd_fst]; exact Finset.sum_congr rfl fun i _ => homog_pow_fst B _ _

lemma monoEval_zero {I : Type u} (B : GradedCommMod2Alg.{v}) (w : I → ℕ) (y : ∀ i, B.A (w i)) :
    monoEval B w y 0 = 1 := Finsupp.prod_zero_index

lemma monoEval_add {I : Type u} (B : GradedCommMod2Alg.{v}) (w : I → ℕ) (y : ∀ i, B.A (w i)) (α β : I →₀ ℕ) :
    monoEval B w y (α + β) = monoEval B w y α * monoEval B w y β :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma monoEval_single_one {I : Type u} (B : GradedCommMod2Alg.{v}) (w : I → ℕ) (y : ∀ i, B.A (w i)) (i : I) :
    monoEval B w y (Finsupp.single i 1) = ⟨w i, y i⟩ := by
  unfold monoEval; rw [Finsupp.prod_single_index (h := fun j k => (⟨w j, y j⟩ : Homog B) ^ k) (pow_zero _), pow_one]

/-- Squarefree product `∏_{i ∈ S} x_i` in `Homog F`. -/
def extEval {I : Type u} (F : GradedCommMod2Alg.{v}) (d : I → ℕ) (x : ∀ i, F.A (d i)) (S : Finset I) : Homog F :=
  ∏ i ∈ S, (⟨d i, x i⟩ : Homog F)

lemma extEval_fst {I : Type u} (F : GradedCommMod2Alg.{v}) (d : I → ℕ) (x : ∀ i, F.A (d i)) (S : Finset I) :
    (extEval F d x S).1 = ∑ i ∈ S, d i := homog_finsetProd_fst F S _

end GradedCommMod2Alg

/-- Monomials and homogeneous pieces of `𝔽₂[y_i]` (weights `w`) and `Λ(x_i)` (degrees `d`). -/
abbrev PolyMono (I : Type u) (w : I → ℕ) (p : ℕ) : Type u := { α : I →₀ ℕ // α.sum (fun i k => k * w i) = p }
abbrev PolyDeg (I : Type u) (w : I → ℕ) (p : ℕ) : Type u := PolyMono I w p →₀ ZMod 2
abbrev ExtMono (I : Type u) (d : I → ℕ) (q : ℕ) : Type u := { S : Finset I // ∑ i ∈ S, d i = q }
abbrev ExtDeg (I : Type u) (d : I → ℕ) (q : ℕ) : Type u := ExtMono I d q →₀ ZMod 2

/-- Weighted polynomial evaluation `𝔽₂[y_i]_p →ₗ B.A p` sending `∏ y_i^{α i}` to its value in `B`. -/
def polyEval {I : Type u} (B : GradedCommMod2Alg.{v}) (w : I → ℕ) (y : ∀ i, B.A (w i)) (p : ℕ) :
    PolyDeg I w p →ₗ[ZMod 2] B.A p :=
  Finsupp.linearCombination (ZMod 2) fun α : PolyMono I w p =>
    degCast ((B.monoEval_fst w y α.1).trans α.2) (B.monoEval w y α.1).2

lemma polyEval_single {I : Type u} (B : GradedCommMod2Alg.{v}) (w : I → ℕ) (y : ∀ i, B.A (w i))
    {p : ℕ} (α : PolyMono I w p) :
    polyEval B w y p (Finsupp.single α 1) = degCast ((B.monoEval_fst w y α.1).trans α.2) (B.monoEval w y α.1).2 := by
  simp [polyEval]

lemma polyEval_mul {I : Type u} (B : GradedCommMod2Alg.{v}) (w : I → ℕ) (y : ∀ i, B.A (w i))
    {p₁ p₂ : ℕ} (α : PolyMono I w p₁) (β : PolyMono I w p₂) :
    B.mul (polyEval B w y p₁ (Finsupp.single α 1)) (polyEval B w y p₂ (Finsupp.single β 1)) =
      polyEval B w y (p₁ + p₂) (Finsupp.single ⟨α.1 + β.1, by
        rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), α.2, β.2]⟩ 1) := by
  rw [polyEval_single, polyEval_single, polyEval_single]
  have h1 : ∀ {m₁ n₁ m₂ n₂ : ℕ} (h₁ : m₁ = n₁) (h₂ : m₂ = n₂) (u : B.A m₁) (v : B.A m₂),
      B.mul (degCast h₁ u) (degCast h₂ v) = degCast (congrArg₂ (· + ·) h₁ h₂) (B.mul u v) := by rintro _ _ _ _ rfl rfl _ _; rfl
  have h2 : ∀ (x z : B.Homog) (hx : x.1 = p₁ + p₂) (hz : z.1 = p₁ + p₂), x = z → degCast hx x.2 = degCast hz z.2 := by
    intro _ _ _ _ h; subst h; rfl
  rw [h1]; exact h2 _ _ _ _ (B.monoEval_add w y α.1 β.1).symm

/-- Exterior monomial evaluation `Λ(x_i)_q →ₗ F.A q` sending `S` to `∏_{i ∈ S} x_i`. -/
def extEvalLin {I : Type u} (F : GradedCommMod2Alg.{v}) (d : I → ℕ) (x : ∀ i, F.A (d i)) (q : ℕ) :
    ExtDeg I d q →ₗ[ZMod 2] F.A q :=
  Finsupp.linearCombination (ZMod 2) fun S : ExtMono I d q =>
    degCast ((F.extEval_fst d x S.1).trans S.2) (F.extEval d x S.1).2

lemma extEvalLin_single {I : Type u} (F : GradedCommMod2Alg.{v}) (d : I → ℕ) (x : ∀ i, F.A (d i))
    {q : ℕ} (S : ExtMono I d q) :
    extEvalLin F d x q (Finsupp.single S 1) = degCast ((F.extEval_fst d x S.1).trans S.2) (F.extEval d x S.1).2 := by
  simp [extEvalLin]

/-- A family `{x_i : F.A (d i)}` is a simple system of generators of `F` if every `d i > 0`
and the squarefree monomials `∏_{i ∈ S} x_i` of degree `q` form an `𝔽₂`-basis of `F.A q`. -/
structure SimpleSystemOfGenerators {I : Type u} (F : GradedCommMod2Alg.{v}) (d : I → ℕ) (x : ∀ i, F.A (d i)) : Prop where
  deg_pos : ∀ i, 0 < d i
  eval_bijective : ∀ q, Function.Bijective (extEvalLin F d x q)

/-- Tensor product multiplication `(B.A p₁ ⊗ F.A q₁) →ₗ (B.A p₂ ⊗ F.A q₂) →ₗ (B.A (p₁+p₂) ⊗ F.A (q₁+q₂))`. -/
def tensorAlgMul (B F : GradedCommMod2Alg.{v}) {p₁ q₁ p₂ q₂ : ℕ} :
    (B.A p₁ ⊗[ZMod 2] F.A q₁) →ₗ[ZMod 2] (B.A p₂ ⊗[ZMod 2] F.A q₂) →ₗ[ZMod 2]
      (B.A (p₁ + p₂) ⊗[ZMod 2] F.A (q₁ + q₂)) :=
  TensorProduct.lift
    { toFun := fun b₁ =>
        { toFun := fun f₁ => TensorProduct.map (B.mul b₁) (F.mul f₁)
          map_add' := fun _ _ => TensorProduct.ext' fun _ _ => by simp [TensorProduct.tmul_add]
          map_smul' := fun _ _ => TensorProduct.ext' fun _ _ => by simp [TensorProduct.tmul_smul] }
      map_add' := fun _ _ => LinearMap.ext fun _ => TensorProduct.ext' fun _ _ => by simp [TensorProduct.add_tmul]
      map_smul' := fun _ _ => LinearMap.ext fun _ => TensorProduct.ext' fun _ _ => by simp [TensorProduct.smul_tmul'] }

@[simp] lemma tensorAlgMul_tmul (B F : GradedCommMod2Alg.{v}) {p₁ q₁ p₂ q₂ : ℕ}
    (b₁ : B.A p₁) (f₁ : F.A q₁) (b₂ : B.A p₂) (f₂ : F.A q₂) :
    tensorAlgMul B F (b₁ ⊗ₜ[ZMod 2] f₁) (b₂ ⊗ₜ[ZMod 2] f₂) = B.mul b₁ b₂ ⊗ₜ[ZMod 2] F.mul f₁ f₂ := rfl

/-! ### 2. The Koszul Model Spectral Sequence `koszulSpecSeq` -/

section KoszulModel

variable (I : Type u) (d : I → ℕ)

/-- Basis monomials `(α, S)` and module `KoszulE I d r p q` of page `r` of the Koszul model. -/
abbrev KoszulMono (r p q : ℕ) : Type u :=
  { m : (I →₀ ℕ) × Finset I //
    (∀ i ∈ m.1.support, r ≤ d i + 1) ∧ (∀ i ∈ m.2, r ≤ d i + 1) ∧
    m.1.sum (fun i k => k * (d i + 1)) = p ∧ ∑ i ∈ m.2, d i = q }

abbrev KoszulE (r p q : ℕ) : Type u := KoszulMono I d r p q →₀ ZMod 2

private lemma zmod2_add_self' {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  simpa [add_smul] using h

private lemma zmod2_sum_symm_zero {ι M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (R : Finset ι) (t : ι → ι → M) (hsymm : ∀ i j, t i j = t j i) (hdiag : ∀ i, t i i = 0) :
    ∑ i ∈ R, ∑ j ∈ R, t i j = 0 := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | insert a R ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [hdiag a, zero_add, Finset.sum_add_distrib, ih, add_zero, Finset.sum_congr rfl (fun j _ => hsymm j a), zmod2_add_self']

private def pickMin {α : Type u} (U : Finset α) (hU : U.Nonempty) : α := by
  classical exact @Finset.min' α (linearOrderOfSTO WellOrderingRel) U hU

private lemma pickMin_mem {α : Type u} (U : Finset α) (hU : U.Nonempty) : pickMin U hU ∈ U := by
  classical exact @Finset.min'_mem α (linearOrderOfSTO WellOrderingRel) U hU

private lemma pickMin_congr {α : Type u} {s t : Finset α} (h : s = t) (ht : t.Nonempty) :
    pickMin s (h.symm ▸ ht) = pickMin t ht := by subst h; rfl

private lemma sum_single_add_deg {α : I →₀ ℕ} {p : ℕ} (hα : α.sum (fun j k => k * (d j + 1)) = p) (i : I) :
    (α + Finsupp.single i 1).sum (fun j k => k * (d j + 1)) = p + (d i + 1) := by
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), hα,
    Finsupp.sum_single_index (zero_mul _), one_mul]

private lemma sum_single_sub_deg {α : I →₀ ℕ} {p : ℕ} (hα : α.sum (fun j k => k * (d j + 1)) = p)
    {i : I} (hi : i ∈ α.support) : (α - Finsupp.single i 1).sum (fun j k => k * (d j + 1)) = p - (d i + 1) ∧ d i + 1 ≤ p := by
  classical
  have hge : 1 ≤ α i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  have hadd : α - Finsupp.single i 1 + Finsupp.single i 1 = α := by
    ext j; by_cases h : j = i
    · subst h; simp; omega
    · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm h), Nat.sub_zero, add_zero]
  have hsum := sum_single_add_deg I d (p := (α - Finsupp.single i 1).sum fun j k => k * (d j + 1)) rfl i
  rw [hadd, hα] at hsum; omega

private lemma sum_erase_deg [DecidableEq I] {S : Finset I} {q : ℕ} (hS : ∑ j ∈ S, d j = q) {i : I} (hi : i ∈ S) :
    ∑ j ∈ S.erase i, d j = q - d i := by have h := Finset.add_sum_erase S d hi; rw [hS] at h; omega

/-- Step a monomial `(α, S)` by replacing `i ∈ S` (with `d i + 1 = r`) by `y_i`. -/
def koszulStep [DecidableEq I] {r p q : ℕ} (m : KoszulMono I d r p q) (i : I) (hi : i ∈ m.1.2) (hdi : d i + 1 = r) :
    KoszulMono I d r (p + r) (q + 1 - r) :=
  ⟨(m.1.1 + Finsupp.single i 1, m.1.2.erase i),
    fun j hj => (Finset.mem_union.mp (Finsupp.support_add hj)).elim (m.2.1 j)
      (fun h2 => by have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset h2); subst heq; omega),
    fun j hj => m.2.2.1 j (Finset.mem_of_mem_erase hj),
    by rw [sum_single_add_deg I d m.2.2.2.1 i, hdi], by rw [sum_erase_deg I d m.2.2.2.2 hi]; omega⟩

private lemma lhom_ext_single_one {α M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {f g : (α →₀ ZMod 2) →ₗ[ZMod 2] M} (h : ∀ a, f (Finsupp.single a 1) = g (Finsupp.single a 1)) : f = g :=
  Finsupp.lhom_ext' fun a => LinearMap.ext fun c => by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, show Finsupp.single a c = c • Finsupp.single a 1 by simp, map_smul, h a]

/-- Koszul differential `d_r (α, S) = ∑_{i ∈ S, d i + 1 = r} (α + e_i, S \ {i})`. -/
def koszulDiff (r p q : ℕ) (_ : r ≤ q + 1) : KoszulE I d r p q →ₗ[ZMod 2] KoszulE I d r (p + r) (q + 1 - r) :=
  Finsupp.linearCombination (ZMod 2) fun m : KoszulMono I d r p q => by
    classical
    exact ∑ i ∈ (m.1.2.filter fun i => d i + 1 = r).attach,
      Finsupp.single (koszulStep I d m i.1 (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp i.2).2) 1

private lemma koszulDiff_comp_diff (r p q : ℕ) (h1 : r ≤ q + 1) (h2 : r ≤ (q + 1 - r) + 1) (x : KoszulE I d r p q) :
    koszulDiff I d r (p + r) (q + 1 - r) h2 (koszulDiff I d r p q h1 x) = 0 := by
  classical
  refine LinearMap.congr_fun (lhom_ext_single_one (f := (koszulDiff I d r (p + r) (q + 1 - r) h2).comp (koszulDiff I d r p q h1)) (g := 0) fun m => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, koszulDiff, Finsupp.linearCombination_single, one_smul, map_sum]
  let R := m.1.2.filter fun i => d i + 1 = r
  let term : I → I → KoszulE I d r (p + r + r) (q + 1 - r + 1 - r) := fun i j =>
    if h : i ∈ R ∧ j ∈ R ∧ i ≠ j then
      let m1 := koszulStep I d m i (Finset.mem_filter.mp h.1).1 (Finset.mem_filter.mp h.1).2
      Finsupp.single (koszulStep I d m1 j (Finset.mem_erase.mpr ⟨h.2.2.symm, (Finset.mem_filter.mp h.2.1).1⟩)
        (Finset.mem_filter.mp h.2.1).2) 1
    else 0
  have hlhs : (∑ x ∈ R.attach, ∑ i ∈ ((koszulStep I d m x.1 (Finset.mem_filter.mp x.2).1
      (Finset.mem_filter.mp x.2).2).1.2.filter fun i => d i + 1 = r).attach,
      Finsupp.single (koszulStep I d (koszulStep I d m x.1 (Finset.mem_filter.mp x.2).1
        (Finset.mem_filter.mp x.2).2) i.1 (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp i.2).2) 1) =
      ∑ i ∈ R, ∑ j ∈ R, term i j := by
    rw [← Finset.sum_attach R (fun i => ∑ j ∈ R, term i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    let m1 := koszulStep I d m i.1 (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp i.2).2
    have hfilt : m1.1.2.filter (fun j => d j + 1 = r) = R.erase i.1 := by ext j; simp [m1, koszulStep, R, and_assoc]
    rw [← Finset.add_sum_erase R (term i.1) i.2, show term i.1 i.1 = 0 by simp [term], zero_add,
      ← Finset.sum_attach (R.erase i.1) (term i.1)]
    refine Finset.sum_bij (fun j _ => ⟨j.1, hfilt ▸ j.2⟩) (fun _ _ => Finset.mem_attach _ _)
      (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
      (fun j _ => ⟨⟨j.1, hfilt.symm ▸ j.2⟩, Finset.mem_attach _ _, rfl⟩) (fun j _ => ?_)
    have hj : j.1 ∈ R.erase i.1 := hfilt ▸ j.2
    dsimp only [term]; rw [dif_pos ⟨i.2, Finset.mem_of_mem_erase hj, (Finset.ne_of_mem_erase hj).symm⟩]
  rw [hlhs]
  exact zmod2_sum_symm_zero R term (fun i j => by
    dsimp only [term]; by_cases h : i ∈ R ∧ j ∈ R ∧ i ≠ j
    · rw [dif_pos h, dif_pos ⟨h.2.1, h.1, h.2.2.symm⟩]; congr 1; apply Subtype.ext; apply Prod.ext
      · change m.1.1 + Finsupp.single i 1 + Finsupp.single j 1 = m.1.1 + Finsupp.single j 1 + Finsupp.single i 1
        rw [add_assoc, add_comm (Finsupp.single i 1), ← add_assoc]
      · exact Finset.erase_right_comm
    · rw [dif_neg h, dif_neg (fun ⟨hj, hi, hne⟩ => h ⟨hi, hj, hne.symm⟩)]) (fun i => by simp [term])

/-- Canonical inclusion `E_{r+1}(K) →ₗ E_r(K)` and projection `E_r(K) →ₗ E_{r+1}(K)`. -/
def koszulIncl (r p q : ℕ) : KoszulE I d (r + 1) p q →ₗ[ZMod 2] KoszulE I d r p q :=
  Finsupp.linearCombination (ZMod 2) fun m : KoszulMono I d (r + 1) p q =>
    Finsupp.single ⟨m.1, fun i hi => le_trans (Nat.le_succ r) (m.2.1 i hi),
      fun i hi => le_trans (Nat.le_succ r) (m.2.2.1 i hi), m.2.2.2.1, m.2.2.2.2⟩ 1

def koszulProj (r p q : ℕ) : KoszulE I d r p q →ₗ[ZMod 2] KoszulE I d (r + 1) p q :=
  Finsupp.linearCombination (ZMod 2) fun m : KoszulMono I d r p q => by
    classical
    exact if h : (∀ i ∈ m.1.1.support, r + 1 ≤ d i + 1) ∧ (∀ i ∈ m.1.2, r + 1 ≤ d i + 1) then
      Finsupp.single ⟨m.1, h.1, h.2, m.2.2.2.1, m.2.2.2.2⟩ 1 else 0

private lemma koszulProj_comp_incl (r p q : ℕ) (x : KoszulE I d (r + 1) p q) :
    koszulProj I d r p q (koszulIncl I d r p q x) = x := by
  classical
  refine LinearMap.congr_fun (lhom_ext_single_one (f := (koszulProj I d r p q).comp (koszulIncl I d r p q)) (g := LinearMap.id) fun m => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, koszulIncl, koszulProj, Finsupp.linearCombination_single, one_smul]
  rw [dif_pos ⟨m.2.1, m.2.2.1⟩]

private lemma koszulIncl_mem_ker (r p q : ℕ) (x : KoszulE I d (r + 1) p q) :
    koszulIncl I d r p q x ∈ specSeqKer (E := KoszulE I d) (koszulDiff I d) r p q := by
  classical
  unfold specSeqKer; split_ifs with hr
  · refine LinearMap.mem_ker.mpr (LinearMap.congr_fun (lhom_ext_single_one (f := (koszulDiff I d r p q hr).comp (koszulIncl I d r p q)) (g := 0) fun m => ?_) x)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, koszulIncl, koszulDiff, Finsupp.linearCombination_single, one_smul]
    exact Finset.sum_eq_zero fun i _ => by have := m.2.2.1 i.1 (Finset.mem_filter.mp i.2).1; have := (Finset.mem_filter.mp i.2).2; omega
  · trivial

private lemma koszulProj_eq_zero_of_im (r p q : ℕ) {x : KoszulE I d r p q}
    (hx : x ∈ specSeqIm (E := KoszulE I d) (koszulDiff I d) r p q) : koszulProj I d r p q x = 0 := by
  classical
  unfold specSeqIm at hx; split_ifs at hx with h
  · rcases hx with ⟨u, rfl⟩
    have hcast : ∀ {p' q' : ℕ} (hp : p' = p) (hq : q' = q) (z : KoszulE I d r p' q'),
        koszulProj I d r p q (bidegCast (E := KoszulE I d r) hp hq z) =
          bidegCast (E := KoszulE I d (r + 1)) hp hq (koszulProj I d r p' q' z) := by rintro _ _ rfl rfl _; rfl
    change koszulProj I d r p q (bidegCast (E := KoszulE I d r) _ _ (koszulDiff I d r _ _ _ u)) = 0
    rw [hcast]
    suffices h0 : (koszulProj I d r _ _).comp (koszulDiff I d r (p - r) (q + r - 1) (by omega)) = 0 by
      rw [show koszulProj I d r _ _ (koszulDiff I d r _ _ _ u) = 0 from LinearMap.congr_fun h0 u, map_zero]
    refine lhom_ext_single_one fun m => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, koszulDiff, Finsupp.linearCombination_single, one_smul, map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      simp only [koszulProj, Finsupp.linearCombination_single, one_smul]
      refine dif_neg fun hcond => ?_
      have hi_mem : i.1 ∈ (m.1.1 + Finsupp.single i.1 1).support := by rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
      have := hcond.1 i.1 hi_mem; have := (Finset.mem_filter.mp i.2).2; omega
  · rw [Submodule.mem_bot] at hx; rw [hx, map_zero]

private lemma koszulStep_U_eq [DecidableEq I] {r p q : ℕ} (m : KoszulMono I d r p q) {i : I}
    (hi : i ∈ m.1.2) (hdi : d i + 1 = r) :
    ((koszulStep I d m i hi hdi).1.1.support ∪ (koszulStep I d m i hi hdi).1.2).filter (fun j => d j + 1 = r) =
      (m.1.1.support ∪ m.1.2).filter (fun j => d j + 1 = r) := by
  ext j; simp only [koszulStep, Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_erase]
  by_cases hji : j = i
  · subst hji; simp [hi]
  · simp [hji]

/-- Contracting homotopy `h : E_r^{p, q} →ₗ E_r^{p - r, q + r - 1}` using `pickMin`. -/
private def koszulHomotopy (r p q : ℕ) (_ : r ≤ p) : KoszulE I d r p q →ₗ[ZMod 2] KoszulE I d r (p - r) (q + r - 1) :=
  Finsupp.linearCombination (ZMod 2) fun m : KoszulMono I d r p q => by
    classical
    let U := (m.1.1.support ∪ m.1.2).filter fun i => d i + 1 = r
    exact if hU : U.Nonempty then
      let i₀ := pickMin U hU
      if hiS : i₀ ∈ m.1.2 then 0
      else
        have hiU : i₀ ∈ U := pickMin_mem U hU; have hdi₀ : d i₀ + 1 = r := (Finset.mem_filter.mp hiU).2
        have hiα : i₀ ∈ m.1.1.support := (Finset.mem_union.mp (Finset.mem_filter.mp hiU).1).elim id (fun h => (hiS h).elim)
        Finsupp.single ⟨(m.1.1 - Finsupp.single i₀ 1, insert i₀ m.1.2),
          fun j hj => m.2.1 j (Finsupp.support_tsub hj),
          fun j hj => (Finset.mem_insert.mp hj).elim (fun h => by subst h; omega) (m.2.2.1 j),
          by rw [(sum_single_sub_deg I d m.2.2.2.1 hiα).1, hdi₀], by rw [Finset.sum_insert hiS, m.2.2.2.2]; omega⟩ 1
    else 0

private lemma bidegCast_single {r p₁ q₁ p q : ℕ} (hp : p₁ = p) (hq : q₁ = q) (m' : KoszulMono I d r p₁ q₁) :
    bidegCast (E := KoszulE I d r) hp hq (Finsupp.single m' 1) =
      Finsupp.single ⟨m'.1, m'.2.1, m'.2.2.1, hp ▸ m'.2.2.2.1, hq ▸ m'.2.2.2.2⟩ 1 := by subst hp; subst hq; rfl

/-- Contracting homotopy decomposition on page `r` (`1 ≤ r`). -/
private lemma koszul_homotopy_decomp (r p q : ℕ) (hr1 : 1 ≤ r) (x : KoszulE I d r p q)
    (hx : x ∈ specSeqKer (E := KoszulE I d) (koszulDiff I d) r p q) :
    x - koszulIncl I d r p q (koszulProj I d r p q x) ∈ specSeqIm (E := KoszulE I d) (koszulDiff I d) r p q := by
  classical
  let dIn : KoszulE I d r p q →ₗ[ZMod 2] KoszulE I d r p q :=
    if hp : r ≤ p then ((bidegCast (E := KoszulE I d r) (Nat.sub_add_cancel hp) (by omega : q + r - 1 + 1 - r = q)).toLinearMap.comp
      (koszulDiff I d r (p - r) (q + r - 1) (by omega))).comp (koszulHomotopy I d r p q hp) else 0
  let hOut : KoszulE I d r p q →ₗ[ZMod 2] KoszulE I d r p q :=
    if hq : r ≤ q + 1 then ((bidegCast (E := KoszulE I d r) (by omega : p + r - r = p) (by omega : q + 1 - r + r - 1 = q)).toLinearMap.comp
      (koszulHomotopy I d r (p + r) (q + 1 - r) (by omega))).comp (koszulDiff I d r p q hq) else 0
  have hdIn_mem : ∀ z, dIn z ∈ specSeqIm (E := KoszulE I d) (koszulDiff I d) r p q := fun z => by
    dsimp only [dIn]; split_ifs with hp
    · unfold specSeqIm; rw [dif_pos ⟨hp, hr1⟩]; exact ⟨koszulHomotopy I d r p q hp z, rfl⟩
    · exact (specSeqIm (E := KoszulE I d) (koszulDiff I d) r p q).zero_mem
  have hhOut_zero : hOut x = 0 := by
    dsimp only [hOut]; split_ifs with hq
    · have hdx : koszulDiff I d r p q hq x = 0 := by unfold specSeqKer at hx; rw [dif_pos hq] at hx; exact hx
      simp [hdx]
    · rfl
  have hid : LinearMap.id = (koszulIncl I d r p q).comp (koszulProj I d r p q) + dIn + hOut := by
    refine lhom_ext_single_one fun m => ?_
    simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply]
    let U := (m.1.1.support ∪ m.1.2).filter fun i => d i + 1 = r
    by_cases hU : U.Nonempty
    · have hproj0 : koszulProj I d r p q (Finsupp.single m 1) = 0 := by
        simp only [koszulProj, Finsupp.linearCombination_single, one_smul]
        refine dif_neg fun hc => ?_; rcases hU with ⟨i, hi⟩
        have hdi : d i + 1 = r := (Finset.mem_filter.mp hi).2
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hi).1 with h1 | h2
        · have := hc.1 i h1; omega
        · have := hc.2 i h2; omega
      rw [hproj0, map_zero, zero_add]
      let i₀ := pickMin U hU; have hi₀U : i₀ ∈ U := pickMin_mem U hU
      have hdi₀ : d i₀ + 1 = r := (Finset.mem_filter.mp hi₀U).2
      let R := m.1.2.filter fun i => d i + 1 = r
      by_cases hiS : i₀ ∈ m.1.2
      · have hdIn0 : dIn (Finsupp.single m 1) = 0 := by
          dsimp only [dIn]; split_ifs with hp
          · simp only [LinearMap.comp_apply, koszulHomotopy, Finsupp.linearCombination_single, one_smul]
            rw [dif_pos hU, dif_pos hiS, map_zero, map_zero]
          · rfl
        have hq_ge : r ≤ q + 1 := by have := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hiS; rw [m.2.2.2.2] at this; omega
        rw [hdIn0, zero_add]; dsimp only [hOut]; rw [dif_pos hq_ge]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, koszulDiff, Finsupp.linearCombination_single, one_smul, map_sum]
        have hi₀R : i₀ ∈ R := Finset.mem_filter.mpr ⟨hiS, hdi₀⟩
        rw [← Finset.add_sum_erase R.attach _ (Finset.mem_attach R ⟨i₀, hi₀R⟩),
          Finset.sum_eq_zero (fun i hi => by
            have hne : i.1 ≠ i₀ := fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h)
            have hU1 : ((koszulStep I d m i.1 (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp i.2).2).1.1.support ∪ (koszulStep I d m i.1 (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp i.2).2).1.2).filter (fun j => d j + 1 = r) = U :=
              koszulStep_U_eq I d m (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp i.2).2
            have hmin1 : pickMin _ (hU1.symm ▸ hU) = i₀ := pickMin_congr hU1 hU
            simp only [koszulHomotopy, Finsupp.linearCombination_single, one_smul]
            rw [dif_pos (hU1.symm ▸ hU), dif_pos (by rw [hmin1]; exact Finset.mem_erase.mpr ⟨hne.symm, hiS⟩), map_zero]), add_zero]
        have hU0 : ((koszulStep I d m i₀ hiS hdi₀).1.1.support ∪ (koszulStep I d m i₀ hiS hdi₀).1.2).filter (fun j => d j + 1 = r) = U := koszulStep_U_eq I d m hiS hdi₀
        have hmin0 : pickMin _ (hU0.symm ▸ hU) = i₀ := pickMin_congr hU0 hU
        simp only [koszulHomotopy, Finsupp.linearCombination_single, one_smul]
        rw [dif_pos (hU0.symm ▸ hU), dif_neg (by rw [hmin0]; exact Finset.notMem_erase i₀ m.1.2), bidegCast_single]
        congr 1; apply Subtype.ext; apply Prod.ext
        · change m.1.1 = m.1.1 + Finsupp.single i₀ 1 - Finsupp.single _ 1; rw [hmin0]; ext j; simp
        · change m.1.2 = insert _ (m.1.2.erase i₀); rw [hmin0, Finset.insert_erase hiS]
      · have hiα : i₀ ∈ m.1.1.support := (Finset.mem_union.mp (Finset.mem_filter.mp hi₀U).1).elim id (fun h => (hiS h).elim)
        have hp_ge : r ≤ p := by have := (sum_single_sub_deg I d m.2.2.2.1 hiα).2; omega
        let m' : KoszulMono I d r (p - r) (q + r - 1) :=
          ⟨(m.1.1 - Finsupp.single i₀ 1, insert i₀ m.1.2), fun j hj => m.2.1 j (Finsupp.support_tsub hj),
            fun j hj => (Finset.mem_insert.mp hj).elim (fun h => by subst h; omega) (m.2.2.1 j),
            by rw [(sum_single_sub_deg I d m.2.2.2.1 hiα).1, hdi₀], by rw [Finset.sum_insert hiS, m.2.2.2.2]; omega⟩
        let crossTerm : {i // i ∈ R} → KoszulE I d r p q := fun i =>
          Finsupp.single ⟨(m.1.1 - Finsupp.single i₀ 1 + Finsupp.single i.1 1, insert i₀ (m.1.2.erase i.1)),
            fun j hj => (Finset.mem_union.mp (Finsupp.support_add hj)).elim (fun h1 => m.2.1 j (Finsupp.support_tsub h1))
              (fun h2 => by have := Finset.mem_singleton.mp (Finsupp.support_single_subset h2); subst this; have := (Finset.mem_filter.mp i.2).2; omega),
            fun j hj => (Finset.mem_insert.mp hj).elim (fun h => by subst h; omega) (fun h => m.2.2.1 j (Finset.mem_of_mem_erase h)),
            by rw [sum_single_add_deg I d (sum_single_sub_deg I d m.2.2.2.1 hiα).1, (Finset.mem_filter.mp i.2).2, hdi₀]; omega,
            by have hdi : d i.1 + 1 = r := (Finset.mem_filter.mp i.2).2
               have hle : d i.1 ≤ q := by rw [← m.2.2.2.2]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mp i.2).1
               rw [Finset.sum_insert (fun h => hiS (Finset.mem_of_mem_erase h)), sum_erase_deg I d m.2.2.2.2 (Finset.mem_filter.mp i.2).1]; omega⟩ 1
        have hdIn_eq : dIn (Finsupp.single m 1) = Finsupp.single m 1 + ∑ i ∈ R.attach, crossTerm i := by
          dsimp only [dIn]; rw [dif_pos hp_ge]
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, koszulHomotopy, Finsupp.linearCombination_single, one_smul]
          rw [dif_pos hU, dif_neg hiS]; simp only [koszulDiff, Finsupp.linearCombination_single, one_smul, map_sum]
          have hfilt' : m'.1.2.filter (fun i => d i + 1 = r) = insert i₀ R := by ext j; simp only [m', R, Finset.mem_filter, Finset.mem_insert]; aesop
          have hi₀R : i₀ ∉ R := fun h => hiS (Finset.mem_filter.mp h).1
          have hmem : ∀ {j}, j ∈ insert i₀ R → j ∈ m'.1.2.filter fun i => d i + 1 = r := fun hj => hfilt'.symm ▸ hj
          have hbij : ∑ i ∈ (m'.1.2.filter fun i => d i + 1 = r).attach, bidegCast (E := KoszulE I d r) (Nat.sub_add_cancel hp_ge) (by omega : q + r - 1 + 1 - r = q)
                (Finsupp.single (koszulStep I d m' i.1 (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp i.2).2) 1) =
              ∑ i ∈ (insert i₀ R).attach, bidegCast (E := KoszulE I d r) (Nat.sub_add_cancel hp_ge) (by omega : q + r - 1 + 1 - r = q)
                (Finsupp.single (koszulStep I d m' i.1 (Finset.mem_filter.mp (hmem i.2)).1 (Finset.mem_filter.mp (hmem i.2)).2) 1) :=
            Finset.sum_bij (fun i _ => ⟨i.1, hfilt' ▸ i.2⟩) (fun _ _ => Finset.mem_attach _ _) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
              (fun i _ => ⟨⟨i.1, hmem i.2⟩, Finset.mem_attach _ _, rfl⟩) (fun _ _ => rfl)
          change ∑ i ∈ (m'.1.2.filter fun i => d i + 1 = r).attach, bidegCast (E := KoszulE I d r) (Nat.sub_add_cancel hp_ge) (by omega : q + r - 1 + 1 - r = q)
              (Finsupp.single (koszulStep I d m' i.1 (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp i.2).2) 1) = _
          rw [hbij, ← Finset.add_sum_erase _ _ (Finset.mem_attach (insert i₀ R) ⟨i₀, Finset.mem_insert_self i₀ R⟩)]
          congr 1
          · rw [bidegCast_single]; congr 1; apply Subtype.ext; apply Prod.ext
            · change m.1.1 - Finsupp.single i₀ 1 + Finsupp.single i₀ 1 = m.1.1; ext j; by_cases h : j = i₀
              · subst h; have := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hiα)); simp; omega
              · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm h), Nat.sub_zero, add_zero]
            · exact Finset.erase_insert hiS
          · refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left (fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h))⟩)
              (fun _ _ => Finset.mem_attach _ _) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
              (fun i _ => ⟨⟨i.1, Finset.mem_insert_of_mem i.2⟩, Finset.mem_erase.mpr ⟨fun h => hi₀R (by rw [← Subtype.mk.inj h]; exact i.2), Finset.mem_attach _ _⟩, rfl⟩)
              (fun i hi => by rw [bidegCast_single]; congr 1; apply Subtype.ext; exact Prod.ext rfl (Finset.erase_insert_of_ne fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h.symm)))
        have hhOut_eq : hOut (Finsupp.single m 1) = ∑ i ∈ R.attach, crossTerm i := by
          by_cases hR : R.Nonempty
          · rcases hR with ⟨j, hj⟩
            have hq_ge : r ≤ q + 1 := by have := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mp hj).1; have := (Finset.mem_filter.mp hj).2; rw [m.2.2.2.2] at *; omega
            dsimp only [hOut]; rw [dif_pos hq_ge]
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, koszulDiff, Finsupp.linearCombination_single, one_smul, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hne : i.1 ≠ i₀ := fun h => hiS (h ▸ (Finset.mem_filter.mp i.2).1)
            have hU1 : ((koszulStep I d m i.1 (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp i.2).2).1.1.support ∪ (koszulStep I d m i.1 (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp i.2).2).1.2).filter (fun j => d j + 1 = r) = U :=
              koszulStep_U_eq I d m (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp i.2).2
            have hmin1 : pickMin _ (hU1.symm ▸ hU) = i₀ := pickMin_congr hU1 hU
            simp only [koszulHomotopy, Finsupp.linearCombination_single, one_smul]
            rw [dif_pos (hU1.symm ▸ hU), dif_neg (by rw [hmin1]; exact fun h => hiS (Finset.mem_of_mem_erase h)), bidegCast_single]
            congr 1; apply Subtype.ext; apply Prod.ext
            · change m.1.1 + Finsupp.single i.1 1 - Finsupp.single _ 1 = m.1.1 - Finsupp.single i₀ 1 + Finsupp.single i.1 1
              rw [hmin1]; ext k; by_cases hk1 : k = i₀ <;> by_cases hk2 : k = i.1
              · exact (hne (hk2.symm.trans hk1)).elim
              · subst hk1; simp [Ne.symm hk2]
              · subst hk2; simp [Ne.symm hk1]
              · simp [Ne.symm hk1, Ne.symm hk2]
            · change insert _ (m.1.2.erase i.1) = insert i₀ (m.1.2.erase i.1); rw [hmin1]
          · rw [Finset.not_nonempty_iff_eq_empty] at hR
            have hempty : ∀ i : {i // i ∈ R}, False := fun i => Finset.notMem_empty i.1 (hR ▸ i.2)
            have h0 : hOut (Finsupp.single m 1) = 0 := by
              dsimp only [hOut]; split_ifs with hq
              · simp only [LinearMap.comp_apply, koszulDiff, Finsupp.linearCombination_single, one_smul]
                rw [Finset.sum_eq_zero (fun i _ => (hempty i).elim), map_zero, map_zero]
              · rfl
            rw [h0, Finset.sum_eq_zero fun i _ => (hempty i).elim]
        rw [hdIn_eq, hhOut_eq, add_assoc, zmod2_add_self', add_zero]
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      have hc : (∀ i ∈ m.1.1.support, r + 1 ≤ d i + 1) ∧ (∀ i ∈ m.1.2, r + 1 ≤ d i + 1) :=
        ⟨fun i hi => by have := m.2.1 i hi; have h2 : i ∉ U := hU.symm ▸ Finset.notMem_empty i; simp only [U, Finset.mem_filter, Finset.mem_union, hi, true_or, true_and] at h2; omega,
         fun i hi => by have := m.2.2.1 i hi; have h2 : i ∉ U := hU.symm ▸ Finset.notMem_empty i; simp only [U, Finset.mem_filter, Finset.mem_union, hi, or_true, true_and] at h2; omega⟩
      have hproj : koszulIncl I d r p q (koszulProj I d r p q (Finsupp.single m 1)) = Finsupp.single m 1 := by
        simp only [koszulProj, koszulIncl, Finsupp.linearCombination_single, one_smul]; rw [dif_pos hc]; simp only [Finsupp.linearCombination_single, one_smul]
      have hdIn0 : dIn (Finsupp.single m 1) = 0 := by
        dsimp only [dIn]; split_ifs with hp
        · simp only [LinearMap.comp_apply, koszulHomotopy, Finsupp.linearCombination_single, one_smul]
          rw [dif_neg (show ¬ U.Nonempty by rw [hU]; exact Finset.not_nonempty_empty), map_zero, map_zero]
        · rfl
      have hhOut0 : hOut (Finsupp.single m 1) = 0 := by
        dsimp only [hOut]; split_ifs with hq
        · simp only [LinearMap.comp_apply, koszulDiff, Finsupp.linearCombination_single, one_smul]
          rw [Finset.sum_eq_zero (fun i _ => by have := hc.2 i.1 (Finset.mem_filter.mp i.2).1; have := (Finset.mem_filter.mp i.2).2; omega), map_zero, map_zero]
        · rfl
      rw [hproj, hdIn0, hhOut0, add_zero, add_zero]
  have h1 := LinearMap.congr_fun hid x
  simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, hhOut_zero, add_zero] at h1
  rw [show x - koszulIncl I d r p q (koszulProj I d r p q x) = dIn x by rw [sub_eq_iff_eq_add, add_comm]; exact h1]
  exact hdIn_mem x

/-- Generic homology equivalence helper avoiding `Finsupp` `AddCommMonoid` instance unfolding. -/
private def mkSpecSeqSuccEquiv {E : ℕ → ℕ → ℕ → Type u}
    [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module (ZMod 2) (E r p q)]
    (diff : ∀ (r p q : ℕ), r ≤ q + 1 → E r p q →ₗ[ZMod 2] E r (p + r) (q + 1 - r)) (r p q : ℕ)
    (incl : E (r + 1) p q →ₗ[ZMod 2] E r p q) (proj : E r p q →ₗ[ZMod 2] E (r + 1) p q)
    (hincl : ∀ x, incl x ∈ specSeqKer diff r p q)
    (hproj_im : ∀ {x}, x ∈ specSeqIm diff r p q → proj x = 0) (hpi : ∀ y, proj (incl y) = y)
    (hip : ∀ x, x ∈ specSeqKer diff r p q → x - incl (proj x) ∈ specSeqIm diff r p q) :
    E (r + 1) p q ≃ₗ[ZMod 2] specSeqHomology diff r p q :=
  let Q := Submodule.comap (specSeqKer diff r p q).subtype (specSeqIm diff r p q)
  let toH : E (r + 1) p q →ₗ[ZMod 2] specSeqHomology diff r p q := Q.mkQ.comp (incl.codRestrict _ hincl)
  let fromH : specSeqHomology diff r p q →ₗ[ZMod 2] E (r + 1) p q :=
    Submodule.liftQ Q (proj.comp (specSeqKer diff r p q).subtype) fun _ hx => hproj_im hx
  { toFun := toH, invFun := fromH, map_add' := map_add toH, map_smul' := map_smul toH, left_inv := hpi
    right_inv := fun z => Quotient.inductionOn' z fun x => by
      change Q.mkQ ⟨incl (proj x.1), hincl _⟩ = Q.mkQ x
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      change incl (proj x.1) - x.1 ∈ specSeqIm diff r p q; rw [← neg_mem_iff, neg_sub]; exact hip x.1 x.2 }

/-- Page-to-page homology isomorphism `E_{r+1}(K) ≃ₗ H(E_r(K), d_r)` for `r ≥ 2`. -/
def koszulSuccEquiv (r p q : ℕ) (hr : 2 ≤ r) :
    KoszulE I d (r + 1) p q ≃ₗ[ZMod 2] specSeqHomology (E := KoszulE I d) (koszulDiff I d) r p q :=
  mkSpecSeqSuccEquiv (koszulDiff I d) r p q (koszulIncl I d r p q) (koszulProj I d r p q)
    (koszulIncl_mem_ker I d r p q) (koszulProj_eq_zero_of_im I d r p q)
    (koszulProj_comp_incl I d r p q) (koszul_homotopy_decomp I d r p q (by omega))

/-- `E_∞^{p, q}` of the Koszul model: `𝔽₂` at `(0, 0)`, `0` elsewhere. -/
abbrev KoszulEInf (p q : ℕ) : Type u := { _x : PUnit.{u + 1} // p = 0 ∧ q = 0 } →₀ ZMod 2

private lemma koszulMono_zero_of_lt {r p q : ℕ} (hp : p < r) (hq : q + 1 < r) (m : KoszulMono I d r p q) :
    m.1 = (0, ∅) := Prod.ext
  (Finsupp.ext fun i => by by_contra hne; have hi := Finsupp.mem_support_iff.mpr hne; have := m.2.1 i hi; have := (sum_single_sub_deg I d m.2.2.2.1 hi).2; omega)
  (Finset.ext fun i => by simp only [Finset.notMem_empty, iff_false]; intro hi; have := m.2.2.1 i hi; have := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hi; rw [m.2.2.2.2] at *; omega)

/-- Stabilization `KoszulE I d r p q ≃ₗ KoszulEInf p q` for `p < r` and `q + 1 < r`. -/
def koszulStabilize (r p q : ℕ) (hp : p < r) (hq : q + 1 < r) : KoszulE I d r p q ≃ₗ[ZMod 2] KoszulEInf.{u} p q := by
  by_cases h0 : p = 0 ∧ q = 0
  · rcases h0 with ⟨rfl, rfl⟩
    let m0 : KoszulMono I d r 0 0 := ⟨(0, ∅), by simp, by simp, Finsupp.sum_zero_index, Finset.sum_empty⟩
    have huniq : ∀ m : KoszulMono I d r 0 0, m = m0 := fun m => Subtype.ext (koszulMono_zero_of_lt I d hp hq m)
    exact LinearEquiv.ofLinearMap
      (Finsupp.linearCombination (ZMod 2) fun _ => Finsupp.single ⟨PUnit.unit, rfl, rfl⟩ (1 : ZMod 2))
      (Finsupp.linearCombination (ZMod 2) fun _ => Finsupp.single m0 (1 : ZMod 2))
      (lhom_ext_single_one fun ⟨u, _⟩ => by cases u; simp [Finsupp.linearCombination_single])
      (lhom_ext_single_one fun m => by simp [Finsupp.linearCombination_single, huniq m])
  · have hemp : IsEmpty (KoszulMono I d r p q) := ⟨fun m => by
      have hm := koszulMono_zero_of_lt I d hp hq m
      exact h0 ⟨by simpa [congrArg Prod.fst hm] using m.2.2.2.1.symm, by simpa [congrArg Prod.snd hm] using m.2.2.2.2.symm⟩⟩
    haveI : Subsingleton (KoszulE I d r p q) := ⟨fun f g => Finsupp.ext fun m => hemp.elim m⟩
    haveI : Subsingleton (KoszulEInf.{u} p q) := ⟨fun f g => Finsupp.ext fun h => (h0 h.2).elim⟩
    exact LinearEquiv.ofLinearMap 0 0 (LinearMap.ext fun _ => Subsingleton.elim _ _) (LinearMap.ext fun _ => Subsingleton.elim _ _)

/-- The **Koszul model spectral sequence** `K(I, d)` with `E_2^{p,q} ≃ₗ 𝔽₂[y_i]_p ⊗ Λ(x_i)_q`. -/
def koszulSpecSeq : Mod2SpecSeq.{u} where
  E := KoszulE I d; d := koszulDiff I d; d_d := koszulDiff_comp_diff I d
  EInf := KoszulEInf.{u}; stabilize r p q _ hp hq := koszulStabilize I d r p q hp hq; succEquiv := koszulSuccEquiv I d

/-- Canonical `E_2` tensor splitting `KoszulE I d 2 p q ≃ₗ PolyDeg I (d · + 1) p ⊗ ExtDeg I d q` when `∀ i, 0 < d i`. -/
def koszulE2Equiv (hd : ∀ i, 0 < d i) (p q : ℕ) :
    KoszulE I d 2 p q ≃ₗ[ZMod 2] PolyDeg I (fun i => d i + 1) p ⊗[ZMod 2] ExtDeg I d q :=
  LinearEquiv.ofLinearMap
    (Finsupp.linearCombination (ZMod 2) fun m : KoszulMono I d 2 p q =>
      Finsupp.single ⟨m.1.1, m.2.2.2.1⟩ 1 ⊗ₜ[ZMod 2] Finsupp.single ⟨m.1.2, m.2.2.2.2⟩ 1)
    (TensorProduct.lift <| Finsupp.linearCombination (ZMod 2) fun α : PolyMono I (fun i => d i + 1) p =>
      Finsupp.linearCombination (ZMod 2) fun S : ExtMono I d q =>
        Finsupp.single ⟨(α.1, S.1), fun i _ => Nat.succ_le_succ (hd i), fun i _ => Nat.succ_le_succ (hd i), α.2, S.2⟩ (1 : ZMod 2))
    (TensorProduct.ext' fun f g => by
      induction f using Finsupp.induction_linear with
      | zero => simp | add _ _ h1 h2 => rw [TensorProduct.add_tmul, map_add, map_add, h1, h2]
      | single α a => induction g using Finsupp.induction_linear with
        | zero => simp | add _ _ h1 h2 => rw [TensorProduct.tmul_add, map_add, map_add, h1, h2]
        | single S b =>
          simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.lift.tmul, Finsupp.linearCombination_single, LinearMap.smul_apply, map_smul, one_smul]
          rw [← TensorProduct.tmul_smul, TensorProduct.smul_tmul', Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one])
    (lhom_ext_single_one fun m => by simp [Finsupp.linearCombination_single])

end KoszulModel

end SymmetryPhysics.Topology.GeometricBordism.BorelSS
