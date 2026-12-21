/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.GeneralizedSymmetries.HigherForm.HigherFormOneFormSymmetries

/-!
# Generalized Symmetries Beyond 1-Form: 2-Groups, Non-Invertible Defects, ABJ, & SymTFT

Extends `HigherFormOneFormSymmetries.lean` to four higher/non-invertible symmetry structures:
1. **Discrete 2-Groups & Postnikov Classes `H³(B G⁽⁰⁾, Γ⁽¹⁾)`:** `Group3Cocycle G A`, coboundaries
   `δ₂ η` (`coboundary_is_3cocycle`), explicit nontrivial classes in `H³(Bℤ₂, ℤ₂)` and
   `H³(Bℤ₂, ℤ₆)`, and exact 2-group splitting / pure 0-form gauging obstruction.
2. **Tambara–Yamagami Categories `TY(A, χ, ε)`:** Fusion ring on `TYObj A := Option A`, quantum
   dimensions (`d(a) = 1`, `d(𝒟) = √|A|`), non-invertibility for `|A| ≥ 2`, explicit `F`-symbols,
   full pentagon theorem for arbitrary `(A, χ, ε)` instantiated on `ℤ₂` (Ising / `SU(2)₂`) and
   `ℤ₃`, intrinsic fiber-functor anomaly (`√2, √3 ∉ ℕ`), and strict `ε = ±1` separation.
3. **4D ABJ Rational-Angle Axial Invertibility Arithmetic (encoded):** Arithmetic model for
   rational axial rotations with ABJ anomaly `k_ABJ : ℤ`, reduced order `M = N / gcd(N, |k_ABJ|)`,
   `√M` weight, Fourier projector `𝒞_M · T_m = (M ∣ m ? 1 : 0)`, divisibility criterion `M = 1 ↔ N ∣ k_ABJ`,
   and arithmetic witnesses for anomaly-free `U(1)_{B-L}` (`k = 0`) and QED `U(1)_A` (`k = 2`).
   (Models the invertibility arithmetic only; does not construct 4D defects, fusion rules, or anomaly inflow.)
4. **Finite Abelian SymTFT (`Z(Vec_{ℤ_N})`) Bosonic Lagrangian Algebras & Electric–Magnetic Duality:**
   Topological spin `θ_N(e, m) = exp(2π i e m / N)`, symmetric mutual braiding
   `B_N((e₁, m₁), (e₂, m₂)) = exp(2π i (e₁ m₂ + e₂ m₁) / N)`, bosonic Lagrangian algebras
   (`∀ x ∈ L, θ_N(x) = 1` and `|L| = N`) classified as `L_d = dℤ_N × (N/d)ℤ_N` with exact count
   `d(N) = |N.divisors|` (contrasted with the 4D AST symplectic count `σ₁(N)`, where at `N = 2`
   the spin-dependent `SO(3)_-` lattice contains the fermion `(1, 1)` with `θ₂(1, 1) = -1`),
   and braided electric–magnetic duality `(e, m) ↦ (m, e)` preserving both `θ_N` and `B_N`.
-/

namespace EverythingIsALie.GeneralizedSymmetries
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open EverythingIsALie.Lie

/-! ### Shared `ℤ_N` Phase Helper -/

/-- Canonical `N`-th root of unity phase `exp(2π i k / N)` for `k : ZMod N`. -/
noncomputable def zmodPhase (N : ℕ) (k : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) / (N : ℂ)))
private lemma zmodPhase_zero (N : ℕ) : zmodPhase N 0 = 1 := by simp [zmodPhase]
private lemma zmodPhase_intCast {N : ℕ} (hN : 1 ≤ N) (z : ℤ) :
    zmodPhase N (z : ZMod N) = Complex.exp (2 * Real.pi * Complex.I * ((z : ℂ) / (N : ℂ))) := by
  have : NeZero N := ⟨by omega⟩; have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases (by rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp : (N : ℤ) ∣ (z - (((z : ZMod N).val : ℕ) : ℤ))) with ⟨q, hq⟩
  have hqC : (z : ℂ) = (((z : ZMod N).val : ℕ) : ℂ) + (N : ℂ) * (q : ℂ) := by
    exact_mod_cast (by linarith : z = (((z : ZMod N).val : ℕ) : ℤ) + (N : ℤ) * q)
  have hdiff : 2 * Real.pi * Complex.I * ((z : ℂ) / (N : ℂ)) =
      2 * Real.pi * Complex.I * ((((z : ZMod N).val : ℕ) : ℂ) / (N : ℂ)) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hqC]; field_simp [hN0]
  unfold zmodPhase; rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
private lemma zmodPhase_add {N : ℕ} (hN : 1 ≤ N) (a b : ZMod N) :
    zmodPhase N (a + b) = zmodPhase N a * zmodPhase N b := by
  have : NeZero N := ⟨by omega⟩
  rw [show a + b = (((a.val : ℤ) + (b.val : ℤ) : ℤ) : ZMod N) by simp, zmodPhase_intCast hN]
  unfold zmodPhase; rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma zmodPhase_star {N : ℕ} (hN : 1 ≤ N) (a : ZMod N) : star (zmodPhase N a) = zmodPhase N (-a) := by
  have : NeZero N := ⟨by omega⟩
  rw [show -a = ((-(a.val : ℤ) : ℤ) : ZMod N) by simp, zmodPhase_intCast hN]
  unfold zmodPhase; rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]; push_cast; ring
private lemma zmodPhase_eq_one_iff {N : ℕ} (hN : 1 ≤ N) (a : ZMod N) : zmodPhase N a = 1 ↔ a = 0 := by
  have : NeZero N := ⟨by omega⟩
  refine ⟨fun h => ?_, by rintro rfl; exact zmodPhase_zero N⟩
  rcases Complex.exp_eq_one_iff.mp h with ⟨n, hn⟩
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdiv : ((a.val : ℂ) / (N : ℂ)) = (n : ℂ) := mul_left_cancel₀ h2pi (by linear_combination hn)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hZ : (a.val : ℤ) = n * (N : ℤ) := by
    exact_mod_cast (by calc (a.val : ℂ) = ((a.val : ℂ) / (N : ℂ)) * (N : ℂ) := by field_simp [hN0]
      _ = (n : ℂ) * (N : ℂ) := by rw [hdiv] : (a.val : ℂ) = (n : ℂ) * (N : ℂ))
  exact (ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp ⟨n, by linarith⟩) (ZMod.val_lt a))

/-! ### 1. Discrete 2-Group Symmetries & Postnikov Classes `H³(B G⁽⁰⁾, Γ⁽¹⁾)` -/

/-- Group 2-cochain coboundary `(δ₂ η)(g₁, g₂, g₃) = η(g₂, g₃) - η(g₁g₂, g₃) + η(g₁, g₂g₃) - η(g₁, g₂)`. -/
def coboundary2 {G A : Type*} [Mul G] [AddCommGroup A] (η : G → G → A) (g₁ g₂ g₃ : G) : A :=
  η g₂ g₃ - η (g₁ * g₂) g₃ + η g₁ (g₂ * g₃) - η g₁ g₂
/-- Exact group 3-cocycle condition with trivial `G`-action on `A`. -/
def Is3Cocycle {G A : Type*} [Mul G] [AddCommGroup A] (β : G → G → G → A) : Prop :=
  ∀ g₁ g₂ g₃ g₄ : G, β g₂ g₃ g₄ - β (g₁ * g₂) g₃ g₄ + β g₁ (g₂ * g₃) g₄ - β g₁ g₂ (g₃ * g₄) + β g₁ g₂ g₃ = 0
/-- Normalization of a 3-cochain: vanishing whenever any argument is `1 ∈ G`. -/
def IsNormalized3Cocycle {G A : Type*} [One G] [Zero A] (β : G → G → G → A) : Prop :=
  (∀ g₂ g₃ : G, β 1 g₂ g₃ = 0) ∧ (∀ g₁ g₃ : G, β g₁ 1 g₃ = 0) ∧ (∀ g₁ g₂ : G, β g₁ g₂ 1 = 0)
/-- `β` is a 3-coboundary iff `β = δ₂ η` for some 2-cochain `η : G → G → A`. -/
def IsCoboundary {G A : Type*} [Mul G] [AddCommGroup A] (β : G → G → G → A) : Prop :=
  ∃ η : G → G → A, ∀ g₁ g₂ g₃ : G, coboundary2 η g₁ g₂ g₃ = β g₁ g₂ g₃
/-- Concrete group 3-cocycle `β ∈ Z³(G, A)`. -/
structure Group3Cocycle (G A : Type*) [Group G] [AddCommGroup A] where
  toFun : G → G → G → A
  cocycle' : Is3Cocycle toFun
instance {G A : Type*} [Group G] [AddCommGroup A] :
    CoeFun (Group3Cocycle G A) (fun _ => G → G → G → A) := ⟨Group3Cocycle.toFun⟩
/-- Every 2-cochain coboundary `δ₂ η` satisfies the exact 3-cocycle equation (`δ₃ ∘ δ₂ = 0`). -/
theorem coboundary_is_3cocycle {G A : Type*} [Group G] [AddCommGroup A] (η : G → G → A) :
    Is3Cocycle (coboundary2 η) := fun _ _ _ _ => by unfold coboundary2; simp only [mul_assoc]; abel
/-- Any normalized 3-coboundary admits a normalized 2-cochain primitive (`η(1, g) = η(g, 1) = 0`). -/
theorem isCoboundary_iff_exists_normalized_primitive {G A : Type*} [Group G] [AddCommGroup A]
    {β : G → G → G → A} (hnorm : IsNormalized3Cocycle β) :
    IsCoboundary β ↔ ∃ η : G → G → A, (∀ g : G, η 1 g = 0 ∧ η g 1 = 0) ∧
      ∀ g₁ g₂ g₃ : G, coboundary2 η g₁ g₂ g₃ = β g₁ g₂ g₃ := by
  refine ⟨fun ⟨η, hη⟩ => ⟨fun a b => η a b - η 1 1, fun g => ⟨?_, ?_⟩, fun g₁ g₂ g₃ => ?_⟩, fun ⟨η, _, hη⟩ => ⟨η, hη⟩⟩
  · have h := hη 1 1 g; rw [hnorm.1 1 g] at h; unfold coboundary2 at h; simp only [one_mul] at h
    calc η 1 g - η 1 1 = η 1 g - η 1 g + η 1 g - η 1 1 := by abel
      _ = 0 := h
  · have h := hη g 1 1; rw [hnorm.2.2 g 1] at h; unfold coboundary2 at h; simp only [mul_one] at h
    calc η g 1 - η 1 1 = -(η 1 1 - η g 1 + η g 1 - η g 1) := by abel
      _ = 0 := by rw [h, neg_zero]
  · rw [← hη g₁ g₂ g₃]; unfold coboundary2; dsimp only; abel
/-- Pushforward of a 3-cocycle along an additive homomorphism `φ : A →+ B`. -/
def Group3Cocycle.map {G A B : Type*} [Group G] [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (β : Group3Cocycle G A) : Group3Cocycle G B :=
  ⟨fun g₁ g₂ g₃ => φ (β g₁ g₂ g₃), fun g₁ g₂ g₃ g₄ => by simpa [map_add, map_sub, map_zero] using congrArg φ (β.cocycle' g₁ g₂ g₃ g₄)⟩
private lemma z2_not_coboundary_of_eval {A : Type*} [AddCommGroup A]
    (β : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → A)
    (h111 : β (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) ≠ 0)
    (h001 : β 1 1 (Multiplicative.ofAdd 1) = 0) (h100 : β (Multiplicative.ofAdd 1) 1 1 = 0) : ¬ IsCoboundary β := by
  rintro ⟨η, hη⟩; let e : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hee : e * e = 1 := by change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd (0 : ZMod 2); congr 1
  have e1 := hη e e e; have e2 := hη 1 1 e; have e3 := hη e 1 1
  rw [h001] at e2; rw [h100] at e3; unfold coboundary2 at e1 e2 e3; simp only [hee, one_mul, mul_one] at e1 e2 e3
  have hsum : (η e e - η 1 e + η e 1 - η e e) + (η 1 e - η 1 e + η 1 e - η 1 1) +
      (η 1 1 - η e 1 + η e 1 - η e 1) = 0 := by abel
  rw [e1, e2, e3] at hsum; exact h111 (by simpa using hsum)
/-- Explicit nontrivial generator of `H³(Bℤ₂, ℤ₂) ≅ ℤ₂`: `β(a, b, c) = a · b · c ∈ ℤ₂`. -/
def z2PostnikovCocycle : Group3Cocycle (Multiplicative (ZMod 2)) (ZMod 2) :=
  ⟨fun g₁ g₂ g₃ => Multiplicative.toAdd g₁ * Multiplicative.toAdd g₂ * Multiplicative.toAdd g₃,
   fun _ _ _ _ => by simp only [toAdd_mul]; ring⟩
theorem z2PostnikovCocycle_normalized : IsNormalized3Cocycle z2PostnikovCocycle.toFun :=
  ⟨fun _ _ => by simp [z2PostnikovCocycle], fun _ _ => by simp [z2PostnikovCocycle], fun _ _ => by simp [z2PostnikovCocycle]⟩
/-- **Nontriviality of `H³(Bℤ₂, ℤ₂)`:** `z2PostnikovCocycle` is NOT a coboundary. -/
theorem z2PostnikovCocycle_not_coboundary : ¬ IsCoboundary z2PostnikovCocycle.toFun :=
  z2_not_coboundary_of_eval _ (by simp [z2PostnikovCocycle]) (by simp [z2PostnikovCocycle]) (by simp [z2PostnikovCocycle])
/-- Embedding `ℤ₂ ↪ ℤ₆` (`x ↦ 3x`) lifting `H³(Bℤ₂, ℤ₂)` into the SM `ℤ₆` 1-form center. -/
def z2ToZ6Hom : ZMod 2 →+ ZMod 6 :=
  ⟨⟨fun x => ((3 * x.val : ℕ) : ZMod 6), by decide⟩, fun a b => by fin_cases a <;> fin_cases b <;> decide⟩
/-- Nontrivial Postnikov class in `H³(Bℤ₂, ℤ₆)` coupling `ℤ₂^{(0)}` to `ℤ₆^{(1)}`. -/
def z2ToZ6PostnikovCocycle : Group3Cocycle (Multiplicative (ZMod 2)) (ZMod 6) := z2PostnikovCocycle.map z2ToZ6Hom
theorem z2ToZ6PostnikovCocycle_not_coboundary : ¬ IsCoboundary z2ToZ6PostnikovCocycle.toFun :=
  z2_not_coboundary_of_eval _ (by simp [z2ToZ6PostnikovCocycle, Group3Cocycle.map, z2PostnikovCocycle]; decide)
    (by simp [z2ToZ6PostnikovCocycle, Group3Cocycle.map, z2PostnikovCocycle])
    (by simp [z2ToZ6PostnikovCocycle, Group3Cocycle.map, z2PostnikovCocycle])
/-- Discrete 2-group `𝔾 = (G⁽⁰⁾, Γ⁽¹⁾, β)` determined by its Postnikov class `β ∈ Z³(G, Γ)`. -/
structure Discrete2Group (G A : Type*) [Group G] [AddCommGroup A] where postnikov : Group3Cocycle G A
/-- Pure 0-form splitting (independent 0-form gauging without `δ₂ B₂ = β`) iff `IsCoboundary β`. -/
def Discrete2Group.HasPureZeroFormSplitting {G A : Type*} [Group G] [AddCommGroup A] (𝔾 : Discrete2Group G A) : Prop :=
  IsCoboundary 𝔾.postnikov.toFun
/-- Split product 2-group `G⁽⁰⁾ × Γ⁽¹⁾` with vanishing Postnikov class. -/
def Discrete2Group.splitProduct (G A : Type*) [Group G] [AddCommGroup A] : Discrete2Group G A :=
  ⟨⟨fun _ _ _ => 0, fun _ _ _ _ => by simp⟩⟩
theorem Discrete2Group.splitProduct_hasSplitting (G A : Type*) [Group G] [AddCommGroup A] :
    (Discrete2Group.splitProduct G A).HasPureZeroFormSplitting :=
  ⟨fun _ _ => 0, fun _ _ _ => by simp [coboundary2, Discrete2Group.splitProduct]⟩
theorem nontrivial_twogroup_obstructs_pure_zero_form_gauging :
    ¬ (Discrete2Group.mk z2PostnikovCocycle).HasPureZeroFormSplitting ∧
    ¬ (Discrete2Group.mk z2ToZ6PostnikovCocycle).HasPureZeroFormSplitting :=
  ⟨z2PostnikovCocycle_not_coboundary, z2ToZ6PostnikovCocycle_not_coboundary⟩

/-! ### 2. Tambara–Yamagami Non-Invertible Fusion Categories `TY(A, χ, ε)` -/

/-- Simple objects of `TY(A, χ, ε)`: invertible `some a` (`a ∈ A`) and duality defect `none` (`𝒟`). -/
abbrev TYObj (A : Type*) := Option A
/-- Exact fusion coefficients `N(x, y, z) ∈ {0, 1}` of `TY(A, χ, ε)`. -/
def tyFusionCoeff {A : Type*} [AddCommGroup A] [DecidableEq A] : TYObj A → TYObj A → TYObj A → ℕ
  | some a, some b, some c => if a + b = c then 1 else 0
  | some _, none, none => 1 | none, some _, none => 1 | none, none, some _ => 1 | _, _, _ => 0
theorem tyFusionCoeff_comm {A : Type*} [AddCommGroup A] [DecidableEq A] (x y z : TYObj A) :
    tyFusionCoeff x y z = tyFusionCoeff y x z := by cases x <;> cases y <;> cases z <;> simp [tyFusionCoeff, add_comm]
theorem tyFusionCoeff_assoc {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] (x y z w : TYObj A) :
    ∑ u : TYObj A, tyFusionCoeff x y u * tyFusionCoeff u z w = ∑ v : TYObj A, tyFusionCoeff x v w * tyFusionCoeff y z v := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp [tyFusionCoeff, Fintype.sum_option]
  · rename_i b c; exact Finset.card_eq_one.mpr ⟨c - b, by ext x; simp [eq_sub_iff_add_eq]⟩
  · rename_i a c; exact (Finset.card_eq_one.mpr ⟨c - a, by ext x; simp [eq_sub_iff_add_eq']⟩).symm
  · rename_i a b c d
    rw [Finset.sum_congr rfl fun x _ => (by split_ifs <;> rfl :
      (if x + c = d then if a + b = x then 1 else 0 else 0) = (if a + b = x then if x + c = d then 1 else 0 else 0))]; simp [add_assoc]
/-- Frobenius–Perron quantum dimension `d(some a) = 1`, `d(𝒟) = √|A|`. -/
noncomputable def tyDim {A : Type*} [Fintype A] : TYObj A → ℝ
  | some _ => 1 | none => Real.sqrt (Fintype.card A)
/-- Exact quantum-dimension multiplicativity `d(x) d(y) = ∑_z N(x, y, z) d(z)`. -/
theorem tyDim_mul {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] (x y : TYObj A) :
    tyDim x * tyDim y = ∑ z : TYObj A, (tyFusionCoeff x y z : ℝ) * tyDim z := by
  cases x <;> cases y <;> simp [tyDim, tyFusionCoeff, Fintype.sum_option, Real.mul_self_sqrt (Nat.cast_nonneg _)]
/-- Invertibility in the `TY(A)` fusion ring: `∃ y, x ⊗ y = some 0`. -/
def TYObj.IsInvertible {A : Type*} [AddCommGroup A] [DecidableEq A] (x : TYObj A) : Prop :=
  ∃ y : TYObj A, ∀ z : TYObj A, tyFusionCoeff x y z = if z = some 0 then 1 else 0
theorem tyGroupObj_isInvertible {A : Type*} [AddCommGroup A] [DecidableEq A] (a : A) :
    TYObj.IsInvertible (some a) := ⟨some (-a), fun z => by cases z <;> simp [tyFusionCoeff, eq_comm]⟩
/-- **Non-Invertibility Theorem:** For `|A| ≥ 2`, `𝒟 = none` has `d(𝒟) = √|A| > 1` and no inverse. -/
theorem tyDuality_noninvertible {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (hA : 2 ≤ Fintype.card A) : 1 < tyDim (none : TYObj A) ∧ ¬ TYObj.IsInvertible (none : TYObj A) := by
  refine ⟨by unfold tyDim; calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt (Fintype.card A) := Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < Fintype.card A)),
    fun ⟨y, hy⟩ => ?_⟩
  cases y with
  | some _ => have h0 := hy (some 0); simp [tyFusionCoeff] at h0
  | none =>
    have hne : ∃ a : A, a ≠ 0 := by
      by_contra hall; push Not at hall
      have := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b => by rw [hall a, hall b]⟩; omega
    rcases hne with ⟨a, ha⟩; have h1 := hy (some a); simp [tyFusionCoeff, ha] at h1
/-- Nondegenerate symmetric unitary bicharacter `χ : A × A → ℂ` for `TY(A, χ, ε)`. -/
structure IsNondegenSymmBicharacter {A : Type*} [AddCommGroup A] (χ : A → A → ℂ) : Prop where
  zero_left : ∀ b : A, χ 0 b = 1
  add_left : ∀ a b c : A, χ (a + b) c = χ a c * χ b c
  symm : ∀ a b : A, χ a b = χ b a
  star_eq : ∀ a b : A, star (χ a b) = χ (-a) b
  nondegen : ∀ a : A, (∀ b : A, χ a b = 1) → a = 0
private lemma IsNondegenSymmBicharacter.add_right {A : Type*} [AddCommGroup A] {χ : A → A → ℂ}
    (hχ : IsNondegenSymmBicharacter χ) (a b c : A) : χ a (b + c) = χ a b * χ a c := by
  rw [hχ.symm a (b + c), hχ.add_left, hχ.symm b a, hχ.symm c a]
/-- Character orthogonality `∑ c : A, χ a c = if a = 0 then |A| else 0`. -/
theorem bicharacter_sum_eq {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {χ : A → A → ℂ} (hχ : IsNondegenSymmBicharacter χ) (a : A) :
    ∑ c : A, χ a c = if a = 0 then (Fintype.card A : ℂ) else 0 := by
  split_ifs with ha
  · subst ha; simp [hχ.zero_left]
  · have hex : ∃ b : A, χ a b ≠ 1 := by by_contra hall; push Not at hall; exact ha (hχ.nondegen a hall)
    rcases hex with ⟨b, hb⟩
    have hshift : χ a b * ∑ c : A, χ a c = ∑ c : A, χ a c := by
      rw [Finset.mul_sum]
      calc ∑ c : A, χ a b * χ a c = ∑ c : A, χ a (b + c) := Finset.sum_congr rfl fun c _ => (hχ.add_right a b c).symm
        _ = ∑ c : A, χ a c := Fintype.sum_equiv (Equiv.addLeft b) _ _ (fun _ => rfl)
    exact (mul_eq_zero.mp (by linear_combination hshift : (χ a b - 1) * ∑ c : A, χ a c = 0)).resolve_left (sub_ne_zero.mpr hb)
/-- Exact Tambara–Yamagami `F`-symbols `[F^{x, y, z}_w]_{u, v}` for `(A, χ, ε)`. -/
noncomputable def tyFSymbol {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (χ : A → A → ℂ) (ε : ℂ) (x y z w u v : TYObj A) : ℂ :=
  if tyFusionCoeff x y u = 1 ∧ tyFusionCoeff u z w = 1 ∧ tyFusionCoeff y z v = 1 ∧ tyFusionCoeff x v w = 1 then
    match x, y, z, w, u, v with
    | some a, none, some b, none, none, none => χ a b
    | none, some a, none, some b, none, none => χ a b
    | none, none, none, none, some a, some b => (ε / (Real.sqrt (Fintype.card A) : ℂ)) * star (χ a b)
    | _, _, _, _, _, _ => 1
  else 0
/-- Full pentagon equation for Tambara–Yamagami `F`-symbols `(A, χ, ε)`. -/
def SatisfiesTYPentagon {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] (χ : A → A → ℂ) (ε : ℂ) : Prop :=
  ∀ x₁ x₂ x₃ x₄ w u p v q : TYObj A, tyFSymbol χ ε u x₃ x₄ w p v * tyFSymbol χ ε x₁ x₂ v w u q =
    ∑ r : TYObj A, tyFSymbol χ ε x₁ x₂ x₃ p u r * tyFSymbol χ ε x₁ r x₄ w p q * tyFSymbol χ ε x₂ x₃ x₄ q r v
private lemma bichar_star_identities {A : Type*} [AddCommGroup A] {χ : A → A → ℂ} (hχ : IsNondegenSymmBicharacter χ) :
    (∀ a b c : A, χ (a - b) c = χ a c * star (χ b c)) ∧ (∀ a b c : A, χ a b * star (χ a c) = star (χ a (c - b))) ∧
    (∀ a b c : A, star (χ (a + b) c) * χ b c = star (χ a c)) ∧ (∀ a b c : A, χ a b * star (χ b (a + c)) = star (χ b c)) ∧
    (∀ a b c : A, star (χ b c) * χ a c = star (χ (b - a) c)) := by
  have hsub : ∀ a b c : A, χ (a - b) c = χ a c * star (χ b c) := fun a b c => by rw [sub_eq_add_neg, hχ.add_left, hχ.star_eq]
  have hunit : ∀ a b : A, χ a b * χ (-a) b = 1 := fun a b => by rw [← hχ.add_left, add_neg_cancel, hχ.zero_left]
  refine ⟨hsub, fun a b c => ?_, fun a b c => ?_, fun a b c => ?_, fun a b c => ?_⟩
  · simpa [star_mul', mul_comm] using (congrArg star (by rw [hχ.symm, hsub, hχ.symm c a, hχ.symm b a] : χ a (c - b) = χ a c * star (χ a b))).symm
  · rw [hχ.star_eq, hχ.star_eq, neg_add, hχ.add_left, mul_assoc, mul_comm (χ (-b) c), hunit, mul_one]
  · rw [hχ.star_eq, hχ.star_eq, hχ.add_right, ← mul_assoc, hχ.symm a b, hunit, one_mul]
  · rw [hχ.star_eq, hχ.star_eq, neg_sub, sub_eq_add_neg, hχ.add_left, mul_comm]
/-- **Full Tambara–Yamagami Pentagon Theorem:** For EVERY finite abelian group `A`, nondegenerate
symmetric bicharacter `χ`, and `ε² = 1`, `tyFSymbol χ ε` satisfies ALL pentagon equations. -/
theorem tyFSymbol_pentagon {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {χ : A → A → ℂ} {ε : ℂ} (hχ : IsNondegenSymmBicharacter χ) (hε : ε ^ 2 = 1) : SatisfiesTYPentagon χ ε := by
  intro x₁ x₂ x₃ x₄ w u p v q
  by_cases hext :
      tyFusionCoeff x₁ x₂ u = 1 ∧ tyFusionCoeff u x₃ p = 1 ∧ tyFusionCoeff p x₄ w = 1 ∧
      tyFusionCoeff x₃ x₄ v = 1 ∧ tyFusionCoeff x₂ v q = 1 ∧ tyFusionCoeff x₁ q w = 1
  · rcases hext with ⟨h1, h2, h3, h4, h5, h6⟩
    rcases bichar_star_identities hχ with ⟨hsub, hsr, hsal, hsar, hsl⟩
    have hcard_pos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨(0 : A)⟩
    have hsqrt_sq : ((Real.sqrt (Fintype.card A) : ℂ)) ^ 2 = (Fintype.card A : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (Fintype.card A))
    have hcard_ne : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsumL : ∀ (a c : A) (f : A → ℂ), (∑ d : A, if a + d = c then f d else 0) = f (c - a) := fun a c f =>
      Finset.sum_eq_single (c - a) (fun d _ hd => by simp [show a + d ≠ c from fun h => hd (eq_sub_of_add_eq' h)])
        (by simp) |>.trans (by simp [add_sub_cancel])
    have hsumR : ∀ (b c : A) (f : A → ℂ), (∑ d : A, if d + b = c then f d else 0) = f (c - b) := fun b c f =>
      Finset.sum_eq_single (c - b) (fun d _ hd => by simp [show d + b ≠ c from fun h => hd (eq_sub_of_add_eq h)])
        (by simp) |>.trans (by simp [sub_add_cancel])
    cases x₁ <;> cases x₂ <;> cases u; all_goals try (simp [tyFusionCoeff] at h1; done)
    all_goals cases x₃ <;> cases p; all_goals try (simp [tyFusionCoeff] at h2; done)
    all_goals cases x₄ <;> cases w; all_goals try (simp [tyFusionCoeff] at h3; done)
    all_goals cases v; all_goals try (simp [tyFusionCoeff] at h4; done)
    all_goals cases q; all_goals try (simp [tyFusionCoeff] at h5; done)
    all_goals
      try simp only [tyFusionCoeff, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at h1 h2 h3 h4 h5 h6
      simp only [Fintype.sum_option, tyFSymbol, tyFusionCoeff, ite_eq_left_iff, zero_ne_one, imp_false, not_not,
        ite_true, ite_false, false_and, and_false, true_and, and_true, mul_zero, zero_mul, add_zero, zero_add,
        Finset.sum_const_zero, mul_ite, ite_mul, one_mul, mul_one]
    · rename_i a c b
      have hterm : ∀ d : A, (ε / (Real.sqrt (Fintype.card A) : ℂ) * star (χ a d)) * χ d c *
          (ε / (Real.sqrt (Fintype.card A) : ℂ) * star (χ d b)) = (ε ^ 2 / (Fintype.card A : ℂ)) * χ (c - a - b) d := fun d => by
        have hchi : star (χ a d) * χ d c * star (χ d b) = χ (c - a - b) d := by rw [hsub, hsub, hχ.symm d c, hχ.symm d b]; ring
        calc (ε / (Real.sqrt (Fintype.card A) : ℂ) * star (χ a d)) * χ d c *
              (ε / (Real.sqrt (Fintype.card A) : ℂ) * star (χ d b))
            = (ε ^ 2 / ((Real.sqrt (Fintype.card A) : ℂ)) ^ 2) * (star (χ a d) * χ d c * star (χ d b)) := by ring
          _ = (ε ^ 2 / (Fintype.card A : ℂ)) * χ (c - a - b) d := by rw [hsqrt_sq, hchi]
      simp_rw [hterm, ← Finset.mul_sum, bicharacter_sum_eq hχ, hε]
      by_cases h1' : a + b = c
      · simp [h1', (by rw [← h1']; abel : c - a - b = 0), hcard_ne]
      · have h0 : c - a - b ≠ 0 := fun h => h1' (by have h' := sub_eq_zero.mp h; rw [sub_eq_iff_eq_add] at h'; rw [h']; abel)
        simp [h1', h0]
    all_goals subst_vars
    all_goals try simp only [add_assoc, eq_self, true_and, and_true, ite_true]
    all_goals try (simp [hχ.add_left, hχ.add_right, hχ.symm, add_comm, mul_comm]; done)
    all_goals first
      | (rw [hsumR, if_pos (sub_add_cancel _ _), ← hsr]; ring)
      | (rw [mul_assoc, hsal])
      | (rw [← mul_assoc, mul_comm (χ _ _), mul_assoc, hsar])
      | (rw [hsumL, if_pos (add_sub_cancel _ _), ← hsl]; ring)
      | (rename_i a b c d; rw [hsumR, if_pos h6]
         have hab : a + (d - c) = b := by rw [← add_sub_assoc, h6, add_sub_cancel_right]
         simp [hab, h6])
      | (rename_i _ b c _; rw [Finset.sum_eq_single (b + c)]
         · simp [add_assoc]
         · intro r _ hr; simp [Ne.symm hr]
         · simp)
  · rw [(by unfold tyFSymbol; split_ifs <;> simp_all : tyFSymbol χ ε u x₃ x₄ w p v * tyFSymbol χ ε x₁ x₂ v w u q = 0),
      Finset.sum_eq_zero fun r _ => by unfold tyFSymbol; split_ifs <;> simp_all]

/-- Canonical nondegenerate symmetric bicharacter `χ_N(a, b) = exp(2π i a b / N)` on `ZMod N`. -/
noncomputable def zmodBicharacter (N : ℕ) (a b : ZMod N) : ℂ := zmodPhase N (a * b)
theorem zmodBicharacter_spec {N : ℕ} (hN : 1 ≤ N) : IsNondegenSymmBicharacter (zmodBicharacter N) :=
  ⟨fun _ => by simp [zmodBicharacter, zmodPhase_zero],
   fun a b c => by unfold zmodBicharacter; rw [add_mul, zmodPhase_add hN],
   fun a b => by unfold zmodBicharacter; rw [mul_comm],
   fun a b => by unfold zmodBicharacter; rw [zmodPhase_star hN, neg_mul],
   fun a ha => (zmodPhase_eq_one_iff hN a).mp (by simpa [zmodBicharacter] using ha 1)⟩
/-- Explicit evaluation `χ₂(a, b) = (-1)^{ab}` on `ZMod 2` (Ising / `SU(2)₂`). -/
theorem zmod2Bicharacter_eval (a b : ZMod 2) : zmodBicharacter 2 a b = if a = 1 ∧ b = 1 then -1 else 1 := by
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
  · simp [zmodBicharacter, zmodPhase]
  · simp [zmodBicharacter, zmodPhase]
  · simp [zmodBicharacter, zmodPhase]
  · simp only [zmodBicharacter, zmodPhase, mul_one, ZMod.val_one, Nat.cast_one, Nat.cast_ofNat, and_self, ite_true]
    rw [show (2 * Real.pi * Complex.I * (1 / 2 : ℂ)) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
/-- Concrete pentagon verification for `TY(ℤ₂, χ₂, ±1)` (Ising & `SU(2)₂`) and `TY(ℤ₃, χ₃, ±1)`. -/
theorem ty_z2_and_z3_pentagon_verified (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    SatisfiesTYPentagon (zmodBicharacter 2) ε ∧ SatisfiesTYPentagon (zmodBicharacter 3) ε := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  exact ⟨tyFSymbol_pentagon (zmodBicharacter_spec (N := 2) (by omega)) hε2,
    tyFSymbol_pentagon (zmodBicharacter_spec (N := 3) (by omega)) hε2⟩
/-- **Non-Invertible Anomaly & Ising vs `SU(2)₂` Separation:** Neither `TY(ℤ₂)` nor `TY(ℤ₃)`
admits a fiber functor (`√2, √3 ∉ ℕ`), and `F(𝒟, 𝒟, 𝒟; 𝒟)_{0, 0} = ε / √2` separates `ε = ±1`. -/
theorem ty_anomaly_and_fs_indicator_separation :
    (¬ ∃ n : ℕ, (n : ℝ) = tyDim (none : TYObj (ZMod 2))) ∧
    (¬ ∃ n : ℕ, (n : ℝ) = tyDim (none : TYObj (ZMod 3))) ∧
    tyFSymbol (zmodBicharacter 2) 1 none none none none (some 0) (some 0) ≠
      tyFSymbol (zmodBicharacter 2) (-1) none none none none (some 0) (some 0) := by
  have hnsq : ∀ k : ℕ, (∀ n ≤ k, n * n ≠ k) → ¬ ∃ n : ℕ, (n : ℝ) = Real.sqrt k := fun k hk ⟨n, hn⟩ => by
    have hnat : n * n = k := by
      exact_mod_cast (by simpa [sq] using (by rw [hn, Real.sq_sqrt (Nat.cast_nonneg k)] : (n : ℝ) ^ 2 = k) : ((n * n : ℕ) : ℝ) = (k : ℕ))
    exact hk n (by nlinarith) hnat
  refine ⟨hnsq 2 (by decide), hnsq 3 (by decide), ?_⟩
  simp only [tyFSymbol, tyFusionCoeff, zmodBicharacter, mul_zero, zmodPhase_zero, star_one, mul_one, and_self, ite_true, ZMod.card, Nat.cast_ofNat]
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  intro heq; have h1 : (1 : ℂ) = -1 := by have := congrArg (· * (Real.sqrt 2 : ℂ)) heq; field_simp [hne] at this; exact this
  norm_num at h1

/-! ### 3. 4D ABJ Rational-Angle Axial Invertibility Arithmetic (Encoded) -/

/-- Arithmetic specification of a rational axial rotation of order `N ≥ 1` (`gcd(p, N) = 1`)
with abelian ABJ anomaly coefficient `kABJ : ℤ`. -/
structure ABJDefect where
  N : ℕ
  hN : 1 ≤ N
  p : ℕ
  hcop : Nat.Coprime p N
  kABJ : ℤ
/-- Classical invertibility divisibility condition `N ∣ kABJ`. -/
def ABJDefect.naiveGaugeInvariant (d : ABJDefect) : Prop := (d.N : ℤ) ∣ d.kABJ
/-- Reduced order `M = N / gcd(N, |kABJ|)` governing rational axial invertibility arithmetic. -/
def abjEffectiveOrder (N : ℕ) (kABJ : ℤ) : ℕ := N / Nat.gcd N kABJ.natAbs
theorem abjEffectiveOrder_pos {N : ℕ} (hN : 1 ≤ N) (kABJ : ℤ) : 1 ≤ abjEffectiveOrder N kABJ :=
  Nat.div_pos (Nat.gcd_le_left _ (by omega)) (Nat.gcd_pos_of_pos_left _ (by omega))
/-- Encoded quantum-dimension weight `√M` associated with reduced order `M`. -/
noncomputable def abjQuantumDim (N : ℕ) (kABJ : ℤ) : ℝ := Real.sqrt (abjEffectiveOrder N kABJ)
/-- Fourier projector `(1 / M) ∑_{a ∈ Fin M} exp(2π i a m / M)` on integer magnetic charge `m`. -/
noncomputable def abjCondensationAction (M : ℕ) (m : ℤ) : ℂ :=
  (1 / (M : ℂ)) * ∑ a : Fin M, zmodPhase M ((a.1 : ZMod M) * (m : ZMod M))
/-- Exact evaluation of the Fourier projector: `1` if `M ∣ m`, else `0`. -/
theorem abjCondensationAction_eq_ite {M : ℕ} (hM : 1 ≤ M) (m : ℤ) :
    abjCondensationAction M m = if (M : ℤ) ∣ m then 1 else 0 := by
  have : NeZero M := ⟨by omega⟩; have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold abjCondensationAction
  let heq : Fin M ≃ ZMod M := ⟨fun a => (a.1 : ZMod M), fun x => ⟨x.val, ZMod.val_lt x⟩,
    fun a => Fin.ext (ZMod.val_natCast_of_lt a.2), ZMod.natCast_zmod_val⟩
  have hsum : ∑ a : Fin M, zmodPhase M ((a.1 : ZMod M) * (m : ZMod M)) = if (m : ZMod M) = 0 then (M : ℂ) else 0 := by
    rw [Fintype.sum_equiv heq _ (fun a => zmodBicharacter M (m : ZMod M) a)
      (fun a => by unfold zmodBicharacter; rw [mul_comm]; rfl), bicharacter_sum_eq (zmodBicharacter_spec hM), ZMod.card]
  rw [hsum]; by_cases hdvd : (M : ℤ) ∣ m
  · simp [hdvd, (ZMod.intCast_zmod_eq_zero_iff_dvd m M).mpr hdvd, hM0]
  · simp [hdvd, mt (ZMod.intCast_zmod_eq_zero_iff_dvd m M).mp hdvd]
theorem abjCondensationAction_idempotent {M : ℕ} (hM : 1 ≤ M) (m : ℤ) :
    abjCondensationAction M m * abjCondensationAction M m = abjCondensationAction M m := by
  rw [abjCondensationAction_eq_ite hM]; split_ifs <;> simp
/-- **Invertibility Arithmetic Criterion:** `abjEffectiveOrder N k = 1 ↔ N ∣ k`. -/
theorem abj_invertible_iff_dvd {N : ℕ} (hN : 1 ≤ N) (k : ℤ) : abjEffectiveOrder N k = 1 ↔ (N : ℤ) ∣ k := by
  unfold abjEffectiveOrder
  refine ⟨fun h1 => ?_, fun hNk => by rw [Nat.gcd_eq_left (Int.ofNat_dvd_left.mp hNk), Nat.div_self (by omega)]⟩
  have heq : Nat.gcd N k.natAbs = N := by have := Nat.mul_div_cancel' (Nat.gcd_dvd_left N k.natAbs); rwa [h1, mul_one] at this
  exact Int.ofNat_dvd_left.mpr (heq ▸ Nat.gcd_dvd_right N k.natAbs)
/-- **Rational Axial Invertibility Dichotomy:** `N ∣ k_ABJ` gives `M = 1` (trivial projector),
whereas `N ∤ k_ABJ` gives `M > 1`, `√M > 1`, and projector vanishing at `m = 1`. -/
theorem abj_noninvertible_dichotomy (d : ABJDefect) :
    (d.naiveGaugeInvariant → abjEffectiveOrder d.N d.kABJ = 1 ∧ abjQuantumDim d.N d.kABJ = 1 ∧
      ∀ m : ℤ, abjCondensationAction (abjEffectiveOrder d.N d.kABJ) m = 1) ∧
    (¬ d.naiveGaugeInvariant → 1 < abjEffectiveOrder d.N d.kABJ ∧ 1 < abjQuantumDim d.N d.kABJ ∧
      abjCondensationAction (abjEffectiveOrder d.N d.kABJ) 1 = 0) := by
  have hpos := abjEffectiveOrder_pos d.hN d.kABJ
  refine ⟨fun hinv => ?_, fun hnon => ?_⟩
  · have h1 := (abj_invertible_iff_dvd d.hN d.kABJ).mpr hinv
    exact ⟨h1, by simp [abjQuantumDim, h1], fun m => by rw [h1, abjCondensationAction_eq_ite (by omega)]; simp⟩
  · have hne1 : abjEffectiveOrder d.N d.kABJ ≠ 1 := mt (abj_invertible_iff_dvd d.hN d.kABJ).mp hnon
    have hgt : 1 < abjEffectiveOrder d.N d.kABJ := by omega
    refine ⟨hgt, by unfold abjQuantumDim; calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (abjEffectiveOrder d.N d.kABJ) := Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hgt), ?_⟩
    rw [abjCondensationAction_eq_ite hpos]
    simp [show ¬ ((abjEffectiveOrder d.N d.kABJ : ℤ) ∣ 1) from fun h => by have := Int.le_of_dvd zero_lt_one h; omega]
/-- Abelian ABJ arithmetic witnesses: anomaly-free `U(1)_{B-L}` (`k = 0`) and QED `U(1)_A` with
abelian `U(1)_em` anomaly (`k = 2`, invertible at `N = 2`, non-trivial order at `N = 3, 5`).
(Non-abelian anomalies such as `SU(2)_L` breaking of `U(1)_{B+L}` are excluded.) -/
theorem abj_physical_witnesses :
    (∀ N : ℕ, 1 ≤ N → abjEffectiveOrder N 0 = 1 ∧ abjQuantumDim N 0 = 1) ∧
    (abjEffectiveOrder 2 2 = 1 ∧ abjEffectiveOrder 3 2 = 3 ∧ 1 < abjQuantumDim 3 2 ∧
     abjCondensationAction (abjEffectiveOrder 3 2) 1 = 0) ∧
    (abjEffectiveOrder 5 2 = 5 ∧ 1 < abjQuantumDim 5 2 ∧
     abjCondensationAction (abjEffectiveOrder 5 2) 1 = 0) := by
  have hQED3 := (abj_noninvertible_dichotomy ⟨3, by omega, 1, by decide, 2⟩).2 (by unfold ABJDefect.naiveGaugeInvariant; decide)
  have hQED5 := (abj_noninvertible_dichotomy ⟨5, by omega, 1, by decide, 2⟩).2 (by unfold ABJDefect.naiveGaugeInvariant; decide)
  exact ⟨fun N hN => by have h1 := (abj_invertible_iff_dvd hN 0).mpr (dvd_zero _); exact ⟨h1, by simp [abjQuantumDim, h1]⟩,
    ⟨by decide, by decide, hQED3.2.1, hQED3.2.2⟩, ⟨by decide, hQED5.2.1, hQED5.2.2⟩⟩

/-! ### 4. Finite Abelian SymTFT (`Z(Vec_{ℤ_N})`) Bosonic Lagrangian Algebras & Duality -/

/-- Topological spin `θ_N(e, m) = exp(2π i e m / N)` in `Z(Vec_{ℤ_N})`. -/
noncomputable def topologicalSpin (N : ℕ) (x : LineCharge N) : ℂ := zmodPhase N (x.1 * x.2)
/-- Symmetric mutual braiding `B_N((e₁, m₁), (e₂, m₂)) = exp(2π i (e₁ m₂ + e₂ m₁) / N)` in `Z(Vec_{ℤ_N})`. -/
noncomputable def symtftBraiding (N : ℕ) (x y : LineCharge N) : ℂ := zmodPhase N (x.1 * y.2 + x.2 * y.1)
theorem topologicalSpin_eq_exp {N : ℕ} (hN : 1 ≤ N) (x : LineCharge N) :
    topologicalSpin N x = Complex.exp (2 * Real.pi * Complex.I * (((x.1.val : ℂ) * (x.2.val : ℂ)) / (N : ℂ))) := by
  have : NeZero N := ⟨by omega⟩; unfold topologicalSpin
  rw [show x.1 * x.2 = (((x.1.val : ℤ) * (x.2.val : ℤ) : ℤ) : ZMod N) by simp, zmodPhase_intCast hN]; push_cast; rfl
/-- Ribbon identity `θ_N(x + y) = θ_N(x) θ_N(y) B_N(x, y)` in `Z(Vec_{ℤ_N})`. -/
theorem topologicalSpin_add {N : ℕ} (hN : 1 ≤ N) (x y : LineCharge N) :
    topologicalSpin N (x + y) = topologicalSpin N x * topologicalSpin N y * symtftBraiding N x y := by
  unfold topologicalSpin symtftBraiding
  rw [← zmodPhase_add hN, ← zmodPhase_add hN]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring
/-- A bosonic Lagrangian algebra in `Z(Vec_{ℤ_N})`: a subgroup of order `N` consisting solely of
bosons (`θ_N(x) = 1` for all `x ∈ L`). Mutual braiding triviality follows automatically. -/
def IsLagrangianAlgebra (N : ℕ) (L : AddSubgroup (LineCharge N)) : Prop :=
  (∀ x ∈ L, topologicalSpin N x = 1) ∧ Nat.card L = N
theorem IsLagrangianAlgebra.braiding_trivial {N : ℕ} (hN : 1 ≤ N) {L : AddSubgroup (LineCharge N)}
    (hL : IsLagrangianAlgebra N L) {x y : LineCharge N} (hx : x ∈ L) (hy : y ∈ L) :
    symtftBraiding N x y = 1 := by
  have hxy := topologicalSpin_add hN x y
  rw [hL.1 (x + y) (L.add_mem hx hy), hL.1 x hx, hL.1 y hy, mul_one, one_mul] at hxy
  exact hxy.symm
private lemma lineCharge_subgroup_card_eq_mul {N : ℕ} (L : AddSubgroup (LineCharge N)) :
    Nat.card L = Nat.card (pureElectricSubgroup N L) * Nat.card (magneticSubgroup N L) := by
  let φ : L →+ magneticSubgroup N L := ⟨⟨fun x => ⟨x.1.2, ⟨x.1.1, x.2⟩⟩, rfl⟩, fun _ _ => rfl⟩
  have hker : φ.ker ≃ pureElectricSubgroup N L :=
    ⟨fun ⟨⟨⟨e, _⟩, h⟩, hm⟩ => ⟨e, by cases congrArg Subtype.val hm; exact h⟩, fun e => ⟨⟨(e.1, 0), e.2⟩, rfl⟩,
     fun ⟨⟨⟨_, _⟩, _⟩, hm⟩ => by cases congrArg Subtype.val hm; rfl, fun _ => rfl⟩
  have hquot : (L ⧸ φ.ker) ≃ magneticSubgroup N L :=
    (QuotientAddGroup.quotientKerEquivOfSurjective φ (fun ⟨m, ⟨e, h⟩⟩ => ⟨⟨(e, m), h⟩, rfl⟩)).toEquiv
  have hlag := AddSubgroup.card_mul_index φ.ker
  change Nat.card φ.ker * Nat.card (L ⧸ φ.ker) = Nat.card L at hlag
  rw [Nat.card_congr hker, Nat.card_congr hquot] at hlag; exact hlag.symm
private lemma zmod_subgroup_min_dvd {N : ℕ} (hN : 1 ≤ N) (S : AddSubgroup (ZMod N)) :
    ∃ d : ℕ, 0 < d ∧ d ∣ N ∧ (d : ZMod N) ∈ S ∧ Nat.card S = N / d := by
  classical
  have : NeZero N := ⟨by omega⟩
  have hex : ∃ n : ℕ, 0 < n ∧ (n : ZMod N) ∈ S := ⟨N, by omega, by simp⟩
  let d := Nat.find hex; have hd_spec : 0 < d ∧ (d : ZMod N) ∈ S := Nat.find_spec hex
  have hd_dvd : ∀ n : ℕ, (n : ZMod N) ∈ S → d ∣ n := fun n hn => by
    have hrem : ((n % d : ℕ) : ZMod N) ∈ S := by
      have hcast : ((d * (n / d) + n % d : ℕ) : ZMod N) = (n : ZMod N) := by rw [Nat.div_add_mod]
      push_cast at hcast
      rw [show ((n % d : ℕ) : ZMod N) = (n : ZMod N) - (n / d) • (d : ZMod N) by rw [nsmul_eq_mul]; linear_combination hcast]
      exact S.sub_mem hn (S.nsmul_mem hd_spec.2 _)
    by_contra hndvd; exact Nat.find_min hex (Nat.mod_lt n hd_spec.1) ⟨Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)), hrem⟩
  have hdN : d ∣ N := hd_dvd N (by simp)
  have hmem : ∀ x : ZMod N, x ∈ S ↔ d ∣ x.val := fun x =>
    ⟨fun hx => hd_dvd x.val (by simpa [ZMod.natCast_zmod_val] using hx), fun ⟨k, hk⟩ => by
      rw [show x = k • (d : ZMod N) by rw [nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hk, ZMod.natCast_zmod_val]]; exact S.nsmul_mem hd_spec.2 k⟩
  have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdN
  have hlt : ∀ a < N / d, a * d < N := fun a ha => lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha hd_spec.1) (by rw [mul_comm, hmul])
  have heq : Fin (N / d) ≃ S :=
    ⟨fun a => ⟨((a.1 * d : ℕ) : ZMod N), (hmem _).mpr <| by rw [ZMod.val_natCast_of_lt (hlt a.1 a.2)]; exact dvd_mul_left d a.1⟩,
     fun x => ⟨x.1.val / d, Nat.div_lt_of_lt_mul (by rw [hmul]; exact ZMod.val_lt x.1)⟩,
     fun ⟨a, ha⟩ => Fin.ext (by dsimp; rw [ZMod.val_natCast_of_lt (hlt a ha), Nat.mul_div_cancel _ hd_spec.1]),
     fun ⟨x, hx⟩ => Subtype.ext (by dsimp; rw [Nat.div_mul_cancel ((hmem x).mp hx), ZMod.natCast_zmod_val])⟩
  exact ⟨d, hd_spec.1, hdN, hd_spec.2, by rw [← Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]⟩
/-- The canonical bosonic Lagrangian subgroup `L_d = dℤ_N × (N/d)ℤ_N` attached to `d ∣ N`. -/
def symtftDivisorLagrangian (N d : ℕ) (hd : 0 < d) : AddSubgroup (LineCharge N) :=
  astLattice N d ⟨0, hd⟩
private lemma symtftDivisorLagrangian_isLagrangian {N d : ℕ} (hN : 1 ≤ N) (hd : d ∣ N) :
    IsLagrangianAlgebra N (symtftDivisorLagrangian N d (Nat.pos_of_dvd_of_pos hd (by omega))) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  refine ⟨fun x hx => ?_, astLattice_card hN hd ⟨0, hd_pos⟩⟩
  let S : AddSubgroup (LineCharge N) :=
    { carrier := { z | (∃ a : ZMod N, z.1 = a * (d : ZMod N)) ∧ (∃ b : ZMod N, z.2 = b * ((N / d : ℕ) : ZMod N)) }
      zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
      add_mem' := fun ⟨⟨a₁, h₁⟩, ⟨b₁, g₁⟩⟩ ⟨⟨a₂, h₂⟩, ⟨b₂, g₂⟩⟩ =>
        ⟨⟨a₁ + a₂, by simp [h₁, h₂, add_mul]⟩, ⟨b₁ + b₂, by simp [g₁, g₂, add_mul]⟩⟩
      neg_mem' := fun ⟨⟨a, h⟩, ⟨b, g⟩⟩ => ⟨⟨-a, by simp [h]⟩, ⟨-b, by simp [g]⟩⟩ }
  have hsub : astLattice N d ⟨0, hd_pos⟩ ≤ S := by
    rw [astLattice, AddSubgroup.closure_le]
    rintro z (rfl | rfl)
    · exact ⟨⟨1, by simp [astGenE]⟩, ⟨0, by simp [astGenE]⟩⟩
    · exact ⟨⟨0, by simp [astGenM]⟩, ⟨1, by simp [astGenM]⟩⟩
  rcases hsub hx with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hmul : ((d : ZMod N) * ((N / d : ℕ) : ZMod N)) = 0 := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hd, ZMod.natCast_self]
  unfold topologicalSpin; rw [ha, hb, show a * (d : ZMod N) * (b * ((N / d : ℕ) : ZMod N)) =
    a * b * ((d : ZMod N) * ((N / d : ℕ) : ZMod N)) by ring, hmul, mul_zero, zmodPhase_zero]
/-- **Exact Classification of Bosonic Lagrangian Algebras in `Z(Vec_{ℤ_N})`:**
`IsLagrangianAlgebra N L` holds iff `L = dℤ_N × (N/d)ℤ_N` for a divisor `d ∣ N`. -/
theorem isLagrangianAlgebra_iff_exists_div {N : ℕ} (hN : 1 ≤ N)
    (L : AddSubgroup (LineCharge N)) :
    IsLagrangianAlgebra N L ↔ ∃ d : ℕ, ∃ hd : d ∣ N, L = symtftDivisorLagrangian N d (Nat.pos_of_dvd_of_pos hd (by omega)) := by
  have : NeZero N := ⟨by omega⟩
  refine ⟨fun ⟨hbos, hcard⟩ => ?_, fun ⟨d, hd, hL⟩ => hL ▸ symtftDivisorLagrangian_isLagrangian hN hd⟩
  rcases zmod_subgroup_min_dvd hN (pureElectricSubgroup N L) with ⟨d, hd_pos, hd_dvd, hd_mem, hd_card⟩
  rcases zmod_subgroup_min_dvd hN (magneticSubgroup N L) with ⟨q', _, hq'_dvd, ⟨e₀, hq'_mem⟩, hq'_card⟩
  have hmul_card := lineCharge_subgroup_card_eq_mul L; rw [hcard, hd_card, hq'_card] at hmul_card
  have hNd_pos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
  have hNq'_eq_d : N / q' = d := Nat.eq_of_mul_eq_mul_left hNd_pos (by rw [← hmul_card, Nat.div_mul_cancel hd_dvd])
  have hq'_eq : q' = N / d := by rw [← hNq'_eq_d, Nat.div_div_self hq'_dvd (by omega)]
  let k : Fin d := ⟨e₀.val % d, Nat.mod_lt _ hd_pos⟩
  have hgenM : astGenM N d k.1 ∈ L := by
    rw [show astGenM N d k.1 = (e₀, (q' : ZMod N)) - (e₀.val / d) • ((d : ZMod N), 0) from
      Prod.ext (by rw [Prod.fst_sub, Prod.smul_fst, astGenM, nsmul_eq_mul]
                   have hc : ((d * (e₀.val / d) + e₀.val % d : ℕ) : ZMod N) = e₀ := by rw [Nat.div_add_mod, ZMod.natCast_zmod_val]
                   push_cast at hc; linear_combination hc)
        (by rw [Prod.snd_sub, Prod.smul_snd, astGenM, smul_zero, sub_zero, hq'_eq])]
    exact L.sub_mem hq'_mem (L.nsmul_mem hd_mem _)
  have hk0 : k.1 = 0 := by
    have hspin : ((k.1 : ZMod N) * ((N / d : ℕ) : ZMod N)) = 0 :=
      (zmodPhase_eq_one_iff hN _).mp (hbos (astGenM N d k.1) hgenM)
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hspin
    have hdvd_k : d ∣ k.1 := by
      rcases hspin with ⟨m, hm⟩
      refine ⟨m, Nat.eq_of_mul_eq_mul_right hNd_pos ?_⟩
      calc k.1 * (N / d) = N * m := hm
        _ = (d * (N / d)) * m := by rw [Nat.mul_div_cancel' hd_dvd]
        _ = d * m * (N / d) := by ring
    exact Nat.eq_zero_of_dvd_of_lt hdvd_k k.2
  have hsub : astLattice N d ⟨0, hd_pos⟩ ≤ L := by
    rw [astLattice, AddSubgroup.closure_le]; rintro z (rfl | rfl)
    · exact hd_mem
    · simpa [hk0] using hgenM
  have h1 : (astLattice N d ⟨0, hd_pos⟩ : Set (LineCharge N)).ncard = N := by
    rw [← Nat.card_coe_set_eq]; exact astLattice_card hN hd_dvd ⟨0, hd_pos⟩
  have h2 : (L : Set (LineCharge N)).ncard = N := by rw [← Nat.card_coe_set_eq]; exact hcard
  exact ⟨d, hd_dvd, (SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hsub (by rw [h1, h2]) (Set.toFinite _))).symm⟩
private lemma symtftDivisorLagrangian_injective {N d₁ d₂ : ℕ} (hN : 1 ≤ N) (hd₁ : d₁ ∣ N) (hd₂ : d₂ ∣ N)
    (heq : symtftDivisorLagrangian N d₁ (Nat.pos_of_dvd_of_pos hd₁ (by omega)) =
           symtftDivisorLagrangian N d₂ (Nat.pos_of_dvd_of_pos hd₂ (by omega))) : d₁ = d₂ := by
  have hpos₁ : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁ (by omega)
  have hpos₂ : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂ (by omega)
  have hmem : ∀ a b : ℕ, a ∣ N → b ∣ N →
      (∃ ha : 0 < a, ∃ hb : 0 < b, symtftDivisorLagrangian N a ha = symtftDivisorLagrangian N b hb) → b ∣ a := by
    intro a b haN hbN ⟨ha, hb, hab⟩
    unfold symtftDivisorLagrangian at hab
    have hgen : astGenE N a ∈ astLattice N b ⟨0, hb⟩ := hab ▸ AddSubgroup.subset_closure (by simp)
    have h2 := ((mem_astLattice_iff hN hbN ⟨0, hb⟩ (astGenE N a)).mp hgen).2
    unfold dszSymp astGenM astGenE at h2
    have hzero : (((N / b : ℕ) * a : ℕ) : ZMod N) = 0 := by
      push_cast; linear_combination h2
    rw [ZMod.natCast_eq_zero_iff] at hzero
    rcases hzero with ⟨m, hm⟩
    have hNb : 0 < N / b := Nat.div_pos (Nat.le_of_dvd (by omega) hbN) hb
    refine ⟨m, Nat.eq_of_mul_eq_mul_left hNb ?_⟩
    calc (N / b) * a = N * m := hm
      _ = (b * (N / b)) * m := by rw [Nat.mul_div_cancel' hbN]
      _ = (N / b) * (b * m) := by ring
  exact Nat.dvd_antisymm (hmem d₂ d₁ hd₂ hd₁ ⟨hpos₂, hpos₁, heq.symm⟩) (hmem d₁ d₂ hd₁ hd₂ ⟨hpos₁, hpos₂, heq⟩)
/-- **Exact Count of Bosonic Lagrangian Algebras in `Z(Vec_{ℤ_N})`:** equals the divisor count `d(N)`. -/
theorem symtft_lagrangian_count {N : ℕ} (hN : 1 ≤ N) :
    Nat.card { L : AddSubgroup (LineCharge N) // IsLagrangianAlgebra N L } = N.divisors.card := by
  classical
  have hbij : Function.Bijective (fun d : N.divisors =>
      (⟨symtftDivisorLagrangian N d.1 (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp d.2).1 (by omega)),
        symtftDivisorLagrangian_isLagrangian hN (Nat.mem_divisors.mp d.2).1⟩ :
        { L : AddSubgroup (LineCharge N) // IsLagrangianAlgebra N L })) := by
    refine ⟨fun d₁ d₂ h => Subtype.ext (symtftDivisorLagrangian_injective hN
      (Nat.mem_divisors.mp d₁.2).1 (Nat.mem_divisors.mp d₂.2).1 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨L, hL⟩
    rcases (isLagrangianAlgebra_iff_exists_div hN L).mp hL with ⟨d, hd, rfl⟩
    exact ⟨⟨d, Nat.mem_divisors.mpr ⟨hd, by omega⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_coe]
/-- Concrete divisor-count sanity checks for `N = 2, 3, 4, 6, 12` (`d(N) = 2, 2, 3, 4, 6`). -/
theorem symtft_lagrangian_count_examples :
    Nat.card { L : AddSubgroup (LineCharge 2) // IsLagrangianAlgebra 2 L } = 2 ∧
    Nat.card { L : AddSubgroup (LineCharge 3) // IsLagrangianAlgebra 3 L } = 2 ∧
    Nat.card { L : AddSubgroup (LineCharge 4) // IsLagrangianAlgebra 4 L } = 3 ∧
    Nat.card { L : AddSubgroup (LineCharge 6) // IsLagrangianAlgebra 6 L } = 4 ∧
    Nat.card { L : AddSubgroup (LineCharge 12) // IsLagrangianAlgebra 12 L } = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [symtft_lagrangian_count (by omega)] <;> decide
/-- Contrast with 4D AST maximal local lattices (`σ₁(2) = 3` vs `d(2) = 2`): at `N = 2`,
the spin-dependent `SO(3)_-` lattice is AST-maximal-local (`IsMaximalLocalLattice 2`),
contains the fermion `(1, 1)` with `θ₂(1, 1) = -1`, and is NOT a bosonic Lagrangian algebra. -/
theorem su2_ast_spin_lattice_not_bosonic_lagrangian :
    IsMaximalLocalLattice 2 (astLattice 2 2 ⟨1, by decide⟩) ∧
    ((1 : ZMod 2), (1 : ZMod 2)) ∈ astLattice 2 2 ⟨1, by decide⟩ ∧
    topologicalSpin 2 ((1 : ZMod 2), (1 : ZMod 2)) = -1 ∧
    ¬ IsLagrangianAlgebra 2 (astLattice 2 2 ⟨1, by decide⟩) := by
  have hmem : ((1 : ZMod 2), (1 : ZMod 2)) ∈ astLattice 2 2 ⟨1, by decide⟩ :=
    AddSubgroup.subset_closure (by simp [astGenM])
  have hspin : topologicalSpin 2 ((1 : ZMod 2), (1 : ZMod 2)) = -1 := by
    unfold topologicalSpin zmodPhase; simp only [mul_one, ZMod.val_one, Nat.cast_one, Nat.cast_ofNat]
    rw [show (2 * Real.pi * Complex.I * (1 / 2 : ℂ)) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
  refine ⟨astLattice_isMaximalLocal (by omega) (by decide) _, hmem, hspin, fun hL => ?_⟩
  have h1 := hL.1 _ hmem; rw [hspin] at h1; norm_num at h1
/-- Braided electric–magnetic duality automorphism `EM(e, m) = (m, e)` of `Z(Vec_{ℤ_N})`. -/
def emDualityMap (N : ℕ) : LineCharge N ≃+ LineCharge N :=
  ⟨⟨fun x => (x.2, x.1), fun x => (x.2, x.1), fun _ => rfl, fun _ => rfl⟩,
   fun _ _ => rfl⟩
theorem emDualityMap_preserves_spin (N : ℕ) (x : LineCharge N) :
    topologicalSpin N (emDualityMap N x) = topologicalSpin N x := by
  simp only [topologicalSpin, emDualityMap, AddEquiv.coe_mk, Equiv.coe_fn_mk, mul_comm]
theorem emDualityMap_preserves_braiding (N : ℕ) (x y : LineCharge N) :
    symtftBraiding N (emDualityMap N x) (emDualityMap N y) = symtftBraiding N x y := by
  simp only [symtftBraiding, emDualityMap, AddEquiv.coe_mk, Equiv.coe_fn_mk]; congr 1; ring
theorem emDualityMap_preserves_lagrangian {N : ℕ} (L : AddSubgroup (LineCharge N)) (hL : IsLagrangianAlgebra N L) :
    IsLagrangianAlgebra N (L.map (emDualityMap N).toAddMonoidHom) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; rw [AddEquiv.coe_toAddMonoidHom, emDualityMap_preserves_spin]; exact hL.1 x hx
  · have heq : L ≃ L.map (emDualityMap N).toAddMonoidHom := Equiv.ofBijective (fun x => ⟨emDualityMap N x.1, ⟨x.1, x.2, rfl⟩⟩)
      ⟨fun _ _ h => Subtype.ext ((emDualityMap N).injective (congrArg Subtype.val h)), fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
    rw [← Nat.card_congr heq]; exact hL.2
private lemma emDualityMap_involutive (N : ℕ) (L : AddSubgroup (LineCharge N)) :
    (L.map (emDualityMap N).toAddMonoidHom).map (emDualityMap N).toAddMonoidHom = L := by
  ext x; simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
  exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ => by cases h; exact hy, fun hx => ⟨emDualityMap N x, ⟨x, hx, rfl⟩, rfl⟩⟩
/-- **Exact Electric–Magnetic Duality Involution** on bosonic Lagrangian algebras of `Z(Vec_{ℤ_N})`. -/
noncomputable def emDualityLagrangianEquiv (N : ℕ) :
    { L : AddSubgroup (LineCharge N) // IsLagrangianAlgebra N L } ≃ { L : AddSubgroup (LineCharge N) // IsLagrangianAlgebra N L } :=
  ⟨fun L => ⟨L.1.map (emDualityMap N).toAddMonoidHom, emDualityMap_preserves_lagrangian L.1 L.2⟩,
   fun L => ⟨L.1.map (emDualityMap N).toAddMonoidHom, emDualityMap_preserves_lagrangian L.1 L.2⟩,
   fun L => Subtype.ext (emDualityMap_involutive N L.1), fun L => Subtype.ext (emDualityMap_involutive N L.1)⟩
theorem emDualityMap_swaps_electric_and_magnetic {N : ℕ} (hN : 1 ≤ N) :
    (symtftDivisorLagrangian N 1 (by omega)).map (emDualityMap N).toAddMonoidHom = symtftDivisorLagrangian N N (by omega) := by
  ext x; rw [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]; unfold symtftDivisorLagrangian
  constructor
  · rintro ⟨y, hy, rfl⟩; rw [mem_astLattice_iff hN (dvd_refl N)]
    have hy2 : y.2 = 0 := by have h1 := ((mem_astLattice_iff hN (one_dvd N) ⟨0, by omega⟩ y).mp hy).1; unfold dszSymp astGenE at h1; simpa using h1
    unfold dszSymp astGenE astGenM emDualityMap; simp [hy2, Nat.div_self (by omega : 0 < N)]
  · intro hx
    have hx1 : x.1 = 0 := by have h2 := ((mem_astLattice_iff hN (dvd_refl N) ⟨0, by omega⟩ x).mp hx).2; unfold dszSymp astGenM at h2; simpa [Nat.div_self (by omega : 0 < N)] using h2
    refine ⟨(x.2, 0), ?_, by ext <;> simp [emDualityMap, hx1]⟩
    rw [mem_astLattice_iff hN (one_dvd N)]; unfold dszSymp astGenE astGenM; simp

/-! ### 5. Master Summary Theorem -/

/-- **Master Summary Theorem for Generalized Symmetries Beyond 1-Form.** -/
theorem generalized_twogroup_noninvertible_symtft_master :
    (IsNormalized3Cocycle z2PostnikovCocycle.toFun ∧
     ¬ (Discrete2Group.mk z2PostnikovCocycle).HasPureZeroFormSplitting ∧
     ¬ (Discrete2Group.mk z2ToZ6PostnikovCocycle).HasPureZeroFormSplitting ∧
     (Discrete2Group.splitProduct (Multiplicative (ZMod 2)) (ZMod 6)).HasPureZeroFormSplitting) ∧
    ((1 < tyDim (none : TYObj (ZMod 2)) ∧ ¬ TYObj.IsInvertible (none : TYObj (ZMod 2))) ∧
     (1 < tyDim (none : TYObj (ZMod 3)) ∧ ¬ TYObj.IsInvertible (none : TYObj (ZMod 3))) ∧
     SatisfiesTYPentagon (zmodBicharacter 2) 1 ∧ SatisfiesTYPentagon (zmodBicharacter 2) (-1) ∧
     SatisfiesTYPentagon (zmodBicharacter 3) 1 ∧
     (¬ ∃ n : ℕ, (n : ℝ) = tyDim (none : TYObj (ZMod 2))) ∧
     (¬ ∃ n : ℕ, (n : ℝ) = tyDim (none : TYObj (ZMod 3))) ∧
     tyFSymbol (zmodBicharacter 2) 1 none none none none (some 0) (some 0) ≠
       tyFSymbol (zmodBicharacter 2) (-1) none none none none (some 0) (some 0)) ∧
    ((∀ d : ABJDefect, d.naiveGaugeInvariant → abjEffectiveOrder d.N d.kABJ = 1) ∧
     (∀ d : ABJDefect, ¬ d.naiveGaugeInvariant →
        1 < abjQuantumDim d.N d.kABJ ∧ abjCondensationAction (abjEffectiveOrder d.N d.kABJ) 1 = 0) ∧
     abjEffectiveOrder 3 2 = 3 ∧ abjEffectiveOrder 5 2 = 5) ∧
    ((∀ (N : ℕ) (hN : 1 ≤ N),
        (∀ x y : LineCharge N, topologicalSpin N (x + y) = topologicalSpin N x * topologicalSpin N y * symtftBraiding N x y) ∧
        Nat.card { L : AddSubgroup (LineCharge N) // IsLagrangianAlgebra N L } = N.divisors.card ∧
        (∀ x : LineCharge N, topologicalSpin N (emDualityMap N x) = topologicalSpin N x) ∧
        (symtftDivisorLagrangian N 1 (by omega)).map (emDualityMap N).toAddMonoidHom = symtftDivisorLagrangian N N (by omega)) ∧
     (IsMaximalLocalLattice 2 (astLattice 2 2 ⟨1, by decide⟩) ∧
      topologicalSpin 2 ((1 : ZMod 2), (1 : ZMod 2)) = -1 ∧
      ¬ IsLagrangianAlgebra 2 (astLattice 2 2 ⟨1, by decide⟩))) :=
  ⟨⟨z2PostnikovCocycle_normalized, nontrivial_twogroup_obstructs_pure_zero_form_gauging.1,
    nontrivial_twogroup_obstructs_pure_zero_form_gauging.2, Discrete2Group.splitProduct_hasSplitting _ _⟩,
   ⟨tyDuality_noninvertible (A := ZMod 2) (by decide), tyDuality_noninvertible (A := ZMod 3) (by decide),
    (ty_z2_and_z3_pentagon_verified 1 (Or.inl rfl)).1, (ty_z2_and_z3_pentagon_verified (-1) (Or.inr rfl)).1,
    (ty_z2_and_z3_pentagon_verified 1 (Or.inl rfl)).2,
    ty_anomaly_and_fs_indicator_separation.1, ty_anomaly_and_fs_indicator_separation.2.1,
    ty_anomaly_and_fs_indicator_separation.2.2⟩,
   ⟨fun d h => ((abj_noninvertible_dichotomy d).1 h).1,
    fun d h => ⟨((abj_noninvertible_dichotomy d).2 h).2.1, ((abj_noninvertible_dichotomy d).2 h).2.2⟩,
    by decide, by decide⟩,
   ⟨fun _ hN => ⟨topologicalSpin_add hN, symtft_lagrangian_count hN, emDualityMap_preserves_spin _,
      emDualityMap_swaps_electric_and_magnetic hN⟩,
    ⟨su2_ast_spin_lattice_not_bosonic_lagrangian.1, su2_ast_spin_lattice_not_bosonic_lagrangian.2.2.1,
     su2_ast_spin_lattice_not_bosonic_lagrangian.2.2.2⟩⟩⟩

end EverythingIsALie.GeneralizedSymmetries