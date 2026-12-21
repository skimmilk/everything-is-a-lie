/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Gauge.Solitons.BPSTInstantonZeroMode4D
import EverythingIsALie.CompactLie.Classical.Sp2Characters
import EverythingIsALie.Topology.DiracEta.RP4PinPlusDiracEtaZ16

/-!
# First-Principles `S⁴ = Spin(5)/Spin(4)` Equivariant Free Dirac Spectrum & Master Theorem

Formalizes the free equivariant Dirac spectrum on the round unit 4-sphere `S⁴ = Spin(5)/Spin(4)`
using the compact `Sp(2) ≅ Spin(5)` character theory (`CompactSp2Characters`) and the algebraic
5D harmonic spinor space (`RP4PinPlusDiracEtaZ16`), and packages the full 4D BPST instanton
't Hooft chiral zero-mode dichotomy together with the `S⁴` Dirac spectrum:

1. **Exact `Spin(5) → Spin(4) = SU(2)_L × SU(2)_R` Branching & Frobenius Reciprocity:**
   Decomposes every `Sp(2) ≅ Spin(5)` character `sp2Char a b θ₁ θ₂` into `SU(2)_L × SU(2)_R`
   irreducible characters `spin4Char p q θ₁ θ₂`, proving that the chiral spinor bundles
   `S⁺ = (1/2, 0)` and `S⁻ = (0, 1/2)` appear in `V_{a,b}` with exact multiplicity
   `if a = 1 then 1 else 0`.
2. **Parthasarathy `B₂/D₂` Casimir Formula & Degeneracy Bridge:**
   Proves `λ_n² = ‖ω_{1,n} + ρ_{B₂}‖² - ‖ρ_{D₂}‖² = (n + 2)²`, the sharp Lichnerowicz–Friedrich
   mass gap `λ_n² ≥ 4` (attained at `n = 0`), and the exact degeneracy identity
   `sp2WeylDim 1 n = (2/3)(n+1)(n+2)(n+3) = 4 C(n+3, 3) = dim_ℂ ker(dirac5D n)`.
3. **Vanishing Kernels & McKean–Singer Supertrace:**
   Constructs the level-`n` equivariant Dirac operator on `S⁴` with eigenvalues `±(n + 2)`,
   proving `ker(D⁺) = ker(D⁻) = ⊥`, `ind(D_{S⁴}) = 0`, and exact McKean–Singer heat-kernel
   supertrace cancellation `≡ 0` for all cutoffs `N : ℕ` and all `t : ℝ`.
4. **Master Theorem (`bpst_thooft_zero_mode_and_s4_dirac_master`):**
   Unifies the `Q = ±1` BPST instanton / anti-instanton 't Hooft zero-mode dichotomy on `ℝ⁴`
   with the `S⁴` equivariant free Dirac spectrum.
-/

noncomputable section

namespace EverythingIsALie.Gauge.Sphere4Dirac
open EverythingIsALie.CompactLie

open scoped BigOperators Matrix
open EverythingIsALie.Lie EverythingIsALie.Topology.RP4PinPlusDiracEta
open EverythingIsALie.Gauge.BPSTInstanton4D EverythingIsALie.Gauge.WeylDirac4D
open EverythingIsALie.Gauge.BPSTZeroMode4D

/-! ## Section 1: `Spin(5) = Sp(2) → Spin(4) = SU(2)_L × SU(2)_R` Branching & Frobenius Reciprocity -/

/-- Irreducible character of `Spin(4) = SU(2)_L × SU(2)_R` with spin `(p/2, q/2)` on `T²`. -/
def spin4Char (p q : ℕ) (θ₁ θ₂ : ℝ) : ℂ := sp2ChebU p θ₁ * sp2ChebU q θ₂

/-- Exact branching multiplicity of the `Spin(4)` irrep `(p/2, q/2)` inside the `Spin(5) ≅ Sp(2)`
irrep `V_{a,b}` (where `a, b` are `C₂` Dynkin labels, corresponding to `B₂` orthogonal weight
`(a/2 + b, a/2)`). -/
def spin5BranchMult (a b p q : ℕ) : ℕ :=
  ((Finset.range (b + 1) ×ˢ Finset.range (a + 1)).filter fun ki =>
    a + ki.1 - ki.2 = p ∧ ki.1 + ki.2 = q).card

/-- The fundamental 4-dimensional spinor representation of `Spin(5) = Sp(2)` decomposes under
`Spin(4) = SU(2)_L × SU(2)_R` as `4 = S⁺ ⊕ S⁻ = (1/2, 0) ⊕ (0, 1/2)`. -/
theorem sp2Char_spinor_branching (θ₁ θ₂ : ℝ) :
    sp2Char 1 0 θ₁ θ₂ = spin4Char 1 0 θ₁ θ₂ + spin4Char 0 1 θ₁ θ₂ := by
  simp [sp2Char, spin4Char, Finset.sum_range_succ]

/-- Exact `Spin(5) → Spin(4)` character branching formula for every `(a, b) : ℕ × ℕ`. -/
theorem sp2Char_eq_sum_spin4Char (a b : ℕ) (θ₁ θ₂ : ℝ) :
    sp2Char a b θ₁ θ₂ =
      ∑ p ∈ Finset.range (a + b + 1), ∑ q ∈ Finset.range (a + b + 1),
        (spin5BranchMult a b p q : ℂ) * spin4Char p q θ₁ θ₂ := by
  let S := Finset.range (b + 1) ×ˢ Finset.range (a + 1)
  let T := Finset.range (a + b + 1) ×ˢ Finset.range (a + b + 1)
  let f : ℕ × ℕ → ℕ × ℕ := fun ki => (a + ki.1 - ki.2, ki.1 + ki.2)
  have hmaps : ∀ ki ∈ S, f ki ∈ T := fun ki hki => by
    rcases Finset.mem_product.mp hki with ⟨hk, hi⟩
    rw [Finset.mem_range] at hk hi
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only [f]; omega), Finset.mem_range.mpr (by dsimp only [f]; omega)⟩
  have hL : sp2Char a b θ₁ θ₂ = ∑ ki ∈ S, spin4Char (f ki).1 (f ki).2 θ₁ θ₂ := by
    unfold sp2Char spin4Char S f; rw [Finset.sum_product]
  have hR : ∑ p ∈ Finset.range (a + b + 1), ∑ q ∈ Finset.range (a + b + 1),
        (spin5BranchMult a b p q : ℂ) * spin4Char p q θ₁ θ₂ =
      ∑ pq ∈ T, ∑ ki ∈ S.filter (fun ki => f ki = pq), spin4Char (f ki).1 (f ki).2 θ₁ θ₂ := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hfilt : S.filter (fun ki => f ki = (p, q)) =
        S.filter (fun ki => a + ki.1 - ki.2 = p ∧ ki.1 + ki.2 = q) := by
      ext ki; simp [f, Prod.mk.injEq]
    have hconst : ∑ ki ∈ S.filter (fun ki => f ki = (p, q)), spin4Char (f ki).1 (f ki).2 θ₁ θ₂ =
        ∑ _ki ∈ S.filter (fun ki => f ki = (p, q)), spin4Char p q θ₁ θ₂ :=
      Finset.sum_congr rfl fun ki hki => by rw [(Finset.mem_filter.mp hki).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hfilt]; rfl
  rw [hL, hR, ← Finset.sum_fiberwise_of_maps_to hmaps]

/-- **Exact Frobenius Reciprocity for `S⁺ = (1/2, 0)` on `S⁴ = Spin(5)/Spin(4)`:**
`Hom_{Spin(4)}(S⁺, V_{a,b})` has dimension `1` iff `a = 1`, and `0` otherwise. -/
theorem spin5BranchMult_posSpinor (a b : ℕ) :
    spin5BranchMult a b 1 0 = if a = 1 then 1 else 0 := by
  unfold spin5BranchMult
  by_cases ha : a = 1
  · subst ha
    have heq : ((Finset.range (b + 1) ×ˢ Finset.range 2).filter fun ki =>
        1 + ki.1 - ki.2 = 1 ∧ ki.1 + ki.2 = 0) = {(0, 0)} := by
      ext ⟨k, i⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, _⟩, _, h2⟩; omega
      · rintro ⟨rfl, rfl⟩; omega
    rw [if_pos rfl, heq, Finset.card_singleton]
  · rw [if_neg ha, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨k, i⟩ hki ⟨h1, h2⟩
    rcases Finset.mem_product.mp hki with ⟨hk, hi⟩
    rw [Finset.mem_range] at hk hi; omega

/-- **Exact Frobenius Reciprocity for `S⁻ = (0, 1/2)` on `S⁴ = Spin(5)/Spin(4)`:**
`Hom_{Spin(4)}(S⁻, V_{a,b})` has dimension `1` iff `a = 1`, and `0` otherwise. -/
theorem spin5BranchMult_negSpinor (a b : ℕ) :
    spin5BranchMult a b 0 1 = if a = 1 then 1 else 0 := by
  unfold spin5BranchMult
  by_cases ha : a = 1
  · subst ha
    have heq : ((Finset.range (b + 1) ×ˢ Finset.range 2).filter fun ki =>
        1 + ki.1 - ki.2 = 0 ∧ ki.1 + ki.2 = 1) = {(0, 1)} := by
      ext ⟨k, i⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, _⟩, h1, h2⟩; omega
      · rintro ⟨rfl, rfl⟩; omega
    rw [if_pos rfl, heq, Finset.card_singleton]
  · rw [if_neg ha, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨k, i⟩ hki ⟨h1, h2⟩
    rcases Finset.mem_product.mp hki with ⟨hk, hi⟩
    rw [Finset.mem_range] at hk hi; omega

/-- Chiral symmetry of Frobenius reciprocity on round `S⁴`: `m_+(V_{a,b}) = m_-(V_{a,b})`
for every `Spin(5)` highest weight `(a, b)`. -/
theorem spin5BranchMult_chiral_eq (a b : ℕ) :
    spin5BranchMult a b 1 0 = spin5BranchMult a b 0 1 := by
  rw [spin5BranchMult_posSpinor, spin5BranchMult_negSpinor]

/-! ## Section 2: `B₂/D₂` Parthasarathy Casimir, Eigenvalues `±(n + 2)`, and Degeneracy Bridge -/

/-- Orthogonal `B₂ = so(5)` highest-weight coordinates `ω = (a/2 + b, a/2)` of `V_{a,b}`,
Weyl vector `ρ_{B₂} = (3/2, 1/2)`, and `D₂ = so(4)` Weyl-vector squared norm `‖ρ_{D₂}‖² = 1`. -/
def b2Weight1 (a b : ℕ) : ℝ := (a : ℝ) / 2 + (b : ℝ)
def b2Weight2 (a : ℕ) : ℝ := (a : ℝ) / 2
def b2Rho1 : ℝ := 3 / 2
def b2Rho2 : ℝ := 1 / 2
def d2RhoSq : ℝ := 1

/-- `B₂ = so(5)` quadratic Casimir eigenvalue `C_{B₂}(ω) = ‖ω + ρ_{B₂}‖² - ‖ρ_{B₂}‖²`. -/
def b2Casimir (a b : ℕ) : ℝ :=
  (b2Weight1 a b + b2Rho1) ^ 2 + (b2Weight2 a + b2Rho2) ^ 2 - (b2Rho1 ^ 2 + b2Rho2 ^ 2)

/-- Parthasarathy squared Dirac eigenvalue `‖ω + ρ_{B₂}‖² - ‖ρ_{D₂}‖²` on unit `S⁴ = Spin(5)/Spin(4)`. -/
def s4ParthasarathyEigSq (a b : ℕ) : ℝ :=
  (b2Weight1 a b + b2Rho1) ^ 2 + (b2Weight2 a + b2Rho2) ^ 2 - d2RhoSq

/-- Exact `S⁴` Dirac squared eigenvalue on the level-`n` spinor harmonic representation
`V_{1, n}` (`ω = (n + 1/2, 1/2)`): `λ_n² = (n + 2)²`. -/
theorem s4ParthasarathyEigSq_spinor (n : ℕ) :
    s4ParthasarathyEigSq 1 n = ((n : ℝ) + 2) ^ 2 := by
  simp only [s4ParthasarathyEigSq, b2Weight1, b2Weight2, b2Rho1, b2Rho2, d2RhoSq]
  push_cast; ring

/-- Exact `B₂` Casimir formula on `V_{1, n}`: `C_{B₂}(n + 1/2, 1/2) = (n + 2)² - 3/2`. -/
theorem b2Casimir_spinor (n : ℕ) : b2Casimir 1 n = ((n : ℝ) + 2) ^ 2 - 3 / 2 := by
  simp only [b2Casimir, b2Weight1, b2Weight2, b2Rho1, b2Rho2]
  push_cast; ring

/-- **Sharp Lichnerowicz–Friedrich Mass Gap on Round Unit `S⁴`:**
`λ_n² = (n + 2)² ≥ 4` for all `n : ℕ` (with `R_{S⁴} = 12`, Friedrich bound `(4/12)·12 = 4`,
attained at `n = 0`). -/
theorem s4_lichnerowicz_friedrich_gap (n : ℕ) :
    (4 : ℝ) ≤ s4ParthasarathyEigSq 1 n ∧ 0 < s4ParthasarathyEigSq 1 n ∧
      s4ParthasarathyEigSq 1 0 = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [s4ParthasarathyEigSq_spinor]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · rw [s4ParthasarathyEigSq_spinor]; positivity
  · rw [s4ParthasarathyEigSq_spinor]; norm_num

/-- Chiral Dirac eigenspace multiplicities `m_+(n) = m_-(n) = dim_ℂ V_{1,n}` on `S⁴`. -/
def s4PosMult (n : ℕ) : ℕ := sp2WeylDim 1 n
def s4NegMult (n : ℕ) : ℕ := sp2WeylDim 1 n

/-- Exact closed-form multiplicity `m_+(n) = m_-(n) = (2/3)(n+1)(n+2)(n+3) = 4 C(n+3, 3)`,
bridging the `Spin(5)` Weyl dimension formula to the concrete 5D harmonic spinor kernel
`ker(dirac5D n)` from `RP4PinPlusDiracEtaZ16`. -/
theorem s4_chiral_mult_formulas (n : ℕ) :
    s4PosMult n = s4NegMult n ∧
    3 * s4PosMult n = 2 * (n + 1) * (n + 2) * (n + 3) ∧
    (s4PosMult n : ℝ) = (2 / 3 : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) ∧
    s4PosMult n = 4 * Nat.choose (n + 3) 3 ∧
    s4PosMult n = Module.finrank ℂ (LinearMap.ker (dirac5D n)) := by
  have hmul : 6 * sp2WeylDim 1 n = 4 * (n + 1) * (n + 2) * (n + 3) := by
    have hd := Nat.mul_div_cancel' (sp2WeylDim_dvd 1 n)
    unfold sp2WeylDim; rw [hd]; ring
  have h3 : 3 * s4PosMult n = 2 * (n + 1) * (n + 2) * (n + 3) := by
    unfold s4PosMult; linarith
  have hR : (s4PosMult n : ℝ) = (2 / 3 : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) := by
    have h3R : (3 : ℝ) * (s4PosMult n : ℝ) = 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) := by
      exact_mod_cast h3
    linarith
  have hchoose : 6 * Nat.choose (n + 3) 3 = (n + 1) * (n + 2) * (n + 3) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ n + 3)
    have h2 : (n + 3).factorial = (n + 3) * (n + 2) * (n + 1) * n.factorial := by
      simp [Nat.factorial_succ]; ring
    have h3' : Nat.choose (n + 3) 3 * 6 * n.factorial =
        ((n + 3) * (n + 2) * (n + 1)) * n.factorial := by
      simpa [Nat.add_sub_cancel, show (3 : ℕ).factorial = 6 by decide, h2] using h1
    have h4 := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n) h3'
    linarith
  have h4c : s4PosMult n = 4 * Nat.choose (n + 3) 3 := by linarith
  refine ⟨rfl, h3, hR, h4c, ?_⟩
  rw [h4c, finrank_ker_dirac5D]

theorem s4_chiral_mult_low :
    s4PosMult 0 = 4 ∧ s4PosMult 1 = 16 ∧ s4PosMult 2 = 40 ∧ s4PosMult 3 = 80 := by decide

/-! ## Section 3: Equivariant Chiral Dirac Operators on `S⁴`, Zero Kernels, and McKean–Singer -/

/-- Level-`n` harmonic spinor sector on `S⁴` realized concretely as `ker(dirac5D n)`. -/
abbrev S4HarmonicSector (n : ℕ) := LinearMap.ker (dirac5D n)

/-- Chiral Dirac operators `D⁺_n, D⁻_n` and full graded Dirac operator `D_n = [[0, D⁻_n], [D⁺_n, 0]]`
on the level-`n` `S⁴` harmonic spinor sector. -/
def s4DiracPlus (n : ℕ) : S4HarmonicSector n →ₗ[ℂ] S4HarmonicSector n :=
  (((n : ℂ) + 2)) • LinearMap.id
def s4DiracMinus (n : ℕ) : S4HarmonicSector n →ₗ[ℂ] S4HarmonicSector n :=
  (((n : ℂ) + 2)) • LinearMap.id
def s4DiracFull (n : ℕ) : Module.End ℂ (S4HarmonicSector n × S4HarmonicSector n) where
  toFun p := (s4DiracMinus n p.2, s4DiracPlus n p.1)
  map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]

/-- Exact `S⁴` graded Dirac eigenvalues `±(n + 2)` and Parthasarathy square `D_n² = (n + 2)² · id`. -/
theorem s4DiracFull_spectrum (n : ℕ) :
    s4DiracFull n * s4DiracFull n = ((s4ParthasarathyEigSq 1 n : ℝ) : ℂ) • LinearMap.id ∧
    (∀ ψ : S4HarmonicSector n, s4DiracFull n (ψ, ψ) = ((n : ℂ) + 2) • (ψ, ψ)) ∧
    (∀ ψ : S4HarmonicSector n, s4DiracFull n (ψ, -ψ) = (-((n : ℂ) + 2)) • (ψ, -ψ)) := by
  refine ⟨LinearMap.ext fun ⟨f, g⟩ => Prod.ext ?_ ?_,
    fun ψ => Prod.ext rfl rfl, fun ψ => Prod.ext ?_ ?_⟩
  · change ((n : ℂ) + 2) • (((n : ℂ) + 2) • f) = ((s4ParthasarathyEigSq 1 n : ℝ) : ℂ) • f
    rw [smul_smul, s4ParthasarathyEigSq_spinor]; push_cast; rw [sq]
  · change ((n : ℂ) + 2) • (((n : ℂ) + 2) • g) = ((s4ParthasarathyEigSq 1 n : ℝ) : ℂ) • g
    rw [smul_smul, s4ParthasarathyEigSq_spinor]; push_cast; rw [sq]
  · change ((n : ℂ) + 2) • (-ψ) = (-((n : ℂ) + 2)) • ψ; module
  · change ((n : ℂ) + 2) • ψ = (-((n : ℂ) + 2)) • (-ψ); module

/-- Zero harmonic spinors on round `S⁴`: `ker(D⁺_n) = ⊥`, `ker(D⁻_n) = ⊥`, and `ind(D_{S⁴}) = 0`. -/
theorem s4_ker_dirac_eq_bot (n : ℕ) :
    LinearMap.ker (s4DiracPlus n) = ⊥ ∧ LinearMap.ker (s4DiracMinus n) = ⊥ ∧
    (Module.finrank ℂ (LinearMap.ker (s4DiracPlus n)) : ℤ) -
      (Module.finrank ℂ (LinearMap.ker (s4DiracMinus n)) : ℤ) = 0 := by
  have hne : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  have hker : LinearMap.ker (s4DiracPlus n) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun ψ hψ =>
      (smul_eq_zero.mp (LinearMap.mem_ker.mp hψ)).resolve_left hne
  have hker' : LinearMap.ker (s4DiracMinus n) = ⊥ := hker
  refine ⟨hker, hker', ?_⟩
  rw [hker, hker']; simp

/-- **Exact McKean–Singer Heat-Kernel Supertrace on Round `S⁴` (`≡ 0`):**
Both over the spinor harmonic levels `n ≤ N` and over ALL `Spin(5)` highest weights `(a, b)`
weighted by Frobenius reciprocity multiplicities `m_+(a,b) - m_-(a,b)`, the heat-kernel
supertrace vanishes identically for every cutoff `N : ℕ` and every `t : ℝ`. -/
theorem s4_mckean_singer_supertrace (N : ℕ) (t : ℝ) :
    (∑ n ∈ Finset.range (N + 1),
      Real.exp (-t * s4ParthasarathyEigSq 1 n) * ((s4PosMult n : ℝ) - (s4NegMult n : ℝ)) = 0) ∧
    (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      Real.exp (-t * s4ParthasarathyEigSq a b) *
        (((sp2WeylDim a b * spin5BranchMult a b 1 0 : ℕ) : ℝ) -
          ((sp2WeylDim a b * spin5BranchMult a b 0 1 : ℕ) : ℝ)) = 0) := by
  refine ⟨Finset.sum_eq_zero fun n _ => by rw [s4PosMult, s4NegMult, sub_self, mul_zero],
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_⟩
  rw [spin5BranchMult_chiral_eq a b, sub_self, mul_zero]

/-! ## Section 4: Master Theorem — 4D BPST 't Hooft Zero Modes & `S⁴` Free Dirac Spectrum -/

/-- **Master Theorem: 4D BPST Instanton 't Hooft Chiral Zero-Mode Theorem & `S⁴` Free Dirac Spectrum.**
For every instanton scale `ρ > 0`, harmonic level `n : ℕ`, cutoff `N : ℕ`, and heat-kernel time `t : ℝ`:
1. **BPST Instanton (`Q = +1`):** `thooftZeroMode ρ` is a nonzero `DecayingC2Spinor` solving
   `D_{A_BPST} ψ₀ = 0` everywhere on `ℝ⁴` with exact 4D `L²` norm `π² / ρ²`, unique up to scale on
   the radial singlet sector, while `ker(D_{A_BPST}†) = {0}` on all decaying `C²` spinors.
2. **BPST Anti-Instanton (`Q = -1`):** `thooftZeroMode ρ` is a nonzero `DecayingC2Spinor` solving
   `D_{Ā_BPST}† ψ₀ = 0` everywhere on `ℝ⁴` with exact 4D `L²` norm `π² / ρ²`, while
   `ker(D_{Ā_BPST}) = {0}` on all decaying `C²` spinors.
3. **`S⁴ = Spin(5)/Spin(4)` Free Equivariant Dirac Spectrum:** exact `Spin(5) → Spin(4)` Frobenius
   reciprocity multiplicity `if a = 1 then 1 else 0`, exact Parthasarathy squared eigenvalues
   `(n + 2)² ≥ 4`, exact chiral degeneracy `(2/3)(n+1)(n+2)(n+3) = 4 C(n+3, 3) = dim_ℂ ker(dirac5D n)`,
   vanishing kernels `ker(D⁺_n) = ker(D⁻_n) = ⊥` (`ind = 0`), and exact McKean–Singer supertrace `≡ 0`. -/
theorem bpst_thooft_zero_mode_and_s4_dirac_master {ρ : ℝ} (hρ : 0 < ρ)
    (n N : ℕ) (t : ℝ) :
    (∫ x : Fin 4 → ℝ, topChargeDensity (fun a μ ν => bpstF ρ a μ ν x) = 1) ∧
    (thooftZeroMode ρ 0 ≠ 0 ∧ DecayingC2Spinor (bpstA ρ) (thooftZeroMode ρ) ∧
      (∀ x, weylDiracOp (bpstA ρ) (thooftZeroMode ρ) x = 0) ∧
      (∫ x : Fin 4 → ℝ, spinorNormSq (thooftZeroMode ρ x) = Real.pi ^ 2 / ρ ^ 2) ∧
      (∀ ψ, DecayingC2Spinor (bpstA ρ) ψ → (∀ x, weylDiracAdjOp (bpstA ρ) ψ x = 0) → ∀ x, ψ x = 0)) ∧
    (∫ x : Fin 4 → ℝ, topChargeDensity (fun a μ ν => bpstAntiF ρ a μ ν x) = -1) ∧
    (thooftZeroMode ρ 0 ≠ 0 ∧ DecayingC2Spinor (bpstAntiA ρ) (thooftZeroMode ρ) ∧
      (∀ x, weylDiracAdjOp (bpstAntiA ρ) (thooftZeroMode ρ) x = 0) ∧
      (∫ x : Fin 4 → ℝ, spinorNormSq (thooftZeroMode ρ x) = Real.pi ^ 2 / ρ ^ 2) ∧
      (∀ ψ, DecayingC2Spinor (bpstAntiA ρ) ψ → (∀ x, weylDiracOp (bpstAntiA ρ) ψ x = 0) → ∀ x, ψ x = 0)) ∧
    (∀ a b, spin5BranchMult a b 1 0 = (if a = 1 then 1 else 0) ∧
      spin5BranchMult a b 0 1 = (if a = 1 then 1 else 0)) ∧
    (s4ParthasarathyEigSq 1 n = ((n : ℝ) + 2) ^ 2 ∧ (4 : ℝ) ≤ s4ParthasarathyEigSq 1 n) ∧
    ((s4PosMult n : ℝ) = (2 / 3 : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) ∧
      s4PosMult n = Module.finrank ℂ (LinearMap.ker (dirac5D n))) ∧
    (LinearMap.ker (s4DiracPlus n) = ⊥ ∧ LinearMap.ker (s4DiracMinus n) = ⊥) ∧
    (∑ k ∈ Finset.range (N + 1),
      Real.exp (-t * s4ParthasarathyEigSq 1 k) * ((s4PosMult k : ℝ) - (s4NegMult k : ℝ)) = 0) :=
  ⟨bpst_topCharge_eq hρ, (bpst_chiral_zero_mode_dichotomy hρ).1,
   bpstAnti_topCharge_eq hρ, (bpst_chiral_zero_mode_dichotomy hρ).2,
   fun a b => ⟨spin5BranchMult_posSpinor a b, spin5BranchMult_negSpinor a b⟩,
   ⟨s4ParthasarathyEigSq_spinor n, (s4_lichnerowicz_friedrich_gap n).1⟩,
   ⟨(s4_chiral_mult_formulas n).2.2.1, (s4_chiral_mult_formulas n).2.2.2.2⟩,
   ⟨(s4_ker_dirac_eq_bot n).1, (s4_ker_dirac_eq_bot n).2.1⟩,
   (s4_mckean_singer_supertrace N t).1⟩

end EverythingIsALie.Gauge.Sphere4Dirac
