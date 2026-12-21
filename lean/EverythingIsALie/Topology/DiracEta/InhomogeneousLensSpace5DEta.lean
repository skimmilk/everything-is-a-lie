/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.RingTheory.RootsOfUnity.Complex
import EverythingIsALie.Topology.DiracEta.LensSpaceDiracEtaZ16
import EverythingIsALie.Topology.DiracEta.HomogeneousLensSpace5DEta
import EverythingIsALie.Topology.DiracEta.LensSpace3DDiracEta

/-!
# First-Principles Dirac Spectrum and Abel `η`-Invariant on Inhomogeneous 5D Lens Spaces

Generalizes the 5D Dirac spectrum and Abel `η`-invariant from homogeneous lens spaces
`L₅(m; 1, 1, 1)` to arbitrary inhomogeneous five-dimensional lens spaces
`L₅(m; w₁, w₂, w₃) = S⁵ / ℤ_m` with coprime rotation weights `w : Fin 3 → ℤ`:
1. Weighted `Spin(6)` action on `P_k(ℂ³) ⊗ Δ₆^±`, weighted spin supertrace `∏ᵢ (ζᵢ⁻¹ - ζᵢ)`,
   and exact equivariance of the chiral Euclidean Dirac operator.
2. Exact 6-variable Cauchy generating function for the equivariant trace asymmetry on `K_k^±`.
3. Cyclic-quotient multiplicity series, Abel limit `t → 1⁻`, and the real trigonometric
   Donnelly formula `-(1 / (4 m)) ∑_{j=1}^{m-1} sin(π q j / m) / ∏ᵢ sin(π wᵢ j / m)`.
4. All-`m` homogeneous recovery `-(m² - 1) / (12 m)` and explicit inhomogeneous separation
   benchmarks (`L₅(4; 1, 1, 1)` vs `L₅(4; 1, 1, 3)` and `L₅(5; 1, 1, 1)` vs `L₅(5; 1, 1, 2)`).
-/

namespace EverythingIsALie.Topology.InhomogeneousLensSpace5D
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

noncomputable section
open EverythingIsALie.Lie Filter
open scoped _root_.Topology

/-! ### 1. Weighted `Spin(6)` Action, Supertrace & Dirac Equivariance -/

private lemma hammingWeight3_eq (b : Fock3) :
    hammingWeight3 b = (if b 0 = true then 1 else 0) + (if b 1 = true then 1 else 0) + (if b 2 = true then 1 else 0) := by
  rw [hammingWeight3, Finset.card_filter, Fin.sum_univ_three]
/-- Weighted `Spin(6)` phase on 3-mode Fock basis states `b : Fock3`. -/
def weightedSpinPhase (ζ : Fin 3 → ℂ) (b : Fock3) : ℂ := ∏ i : Fin 3, (ζ i) ^ (if b i then (-1 : ℤ) else (1 : ℤ))
/-- When all three phases coincide, `weightedSpinPhase` agrees with `spinPhase`. -/
theorem weightedSpinPhase_const (ζ₀ : ℂ) (b : Fock3) : weightedSpinPhase (fun _ => ζ₀) b = spinPhase ζ₀ b := by
  simp only [weightedSpinPhase, spinPhase, hammingWeight3_eq, Fin.prod_univ_three]
  cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zpow_neg, zpow_one] <;>
    (by_cases hz : ζ₀ = 0; · subst hz; norm_num [zpow_neg, zpow_ofNat]
     · norm_num [zpow_neg, zpow_ofNat]; try field_simp [hz])
/-- Exact weighted spin supertrace `Tr_{Δ₆⁻} - Tr_{Δ₆⁺} = ∏ᵢ (ζᵢ⁻¹ - ζᵢ)`. -/
theorem weightedSpinPhase_supertrace (ζ : Fin 3 → ℂ) :
    (∑ b : Chiral3 false, weightedSpinPhase ζ b.val) - (∑ b : Chiral3 true, weightedSpinPhase ζ b.val) = ∏ i : Fin 3, ((ζ i)⁻¹ - ζ i) := by
  have h : ∀ s : Bool, ∑ b : Chiral3 s, weightedSpinPhase ζ b.val =
      ∑ b ∈ Finset.univ.filter (fun b : Fock3 => decide (Even (hammingWeight3 b)) = s), weightedSpinPhase ζ b :=
    fun s => (Finset.sum_subtype _ (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _).symm
  rw [h false, h true,
    show Finset.univ.filter (fun b : Fock3 => decide (Even (hammingWeight3 b)) = false) = {![true, false, false], ![false, true, false], ![false, false, true], ![true, true, true]} by decide,
    show Finset.univ.filter (fun b : Fock3 => decide (Even (hammingWeight3 b)) = true) = {![false, false, false], ![true, true, false], ![true, false, true], ![false, true, true]} by decide]
  simp [weightedSpinPhase, Fin.prod_univ_three, zpow_neg]; ring

/-- Weighted phase on degree-`k` monomials in `(z₁, z₂, z₃, z̄₁, z̄₂, z̄₃)` and its trace on `P_k(ℂ³)`. -/
def weightedPolyPhase (ζ : Fin 3 → ℂ) {k : ℕ} (α : MultiIdx6 k) : ℂ :=
  ∏ i : Fin 3, (ζ i) ^ (2 * ((α.1.count (Sum.inl i) : ℤ) - (α.1.count (Sum.inr i) : ℤ)))
def weightedPolyTrace (ζ : Fin 3 → ℂ) (k : ℕ) : ℂ := ∑ α : MultiIdx6 k, weightedPolyPhase ζ α
private lemma deg_eq_sum_count {k : ℕ} (α : MultiIdx6 k) :
    holDeg α = ∑ i : Fin 3, α.1.count (Sum.inl i) ∧ antiDeg α = ∑ i : Fin 3, α.1.count (Sum.inr i) := by
  change (Multiset.filterMap Sum.getLeft? α.1).card = _ ∧ (Multiset.filterMap Sum.getRight? α.1).card = _
  generalize α.1 = m; induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih => cases x with
    | inl j => exact ⟨by rw [Multiset.filterMap_cons_some Sum.getLeft? (Sum.inl j) s rfl, Multiset.card_cons, ih.1]; simp [Multiset.count_cons, Finset.sum_add_distrib],
        by rw [Multiset.filterMap_cons_none _ s rfl, ih.2]; exact Finset.sum_congr rfl fun i _ => (Multiset.count_cons_of_ne (by simp) s).symm⟩
    | inr j => exact ⟨by rw [Multiset.filterMap_cons_none _ s rfl, ih.1]; exact Finset.sum_congr rfl fun i _ => (Multiset.count_cons_of_ne (by simp) s).symm,
        by rw [Multiset.filterMap_cons_some Sum.getRight? (Sum.inr j) s rfl, Multiset.card_cons, ih.2]; simp [Multiset.count_cons, Finset.sum_add_distrib]⟩
theorem weightedPolyPhase_const {ζ₀ : ℂ} (hζ₀ : ζ₀ ≠ 0) {k : ℕ} (α : MultiIdx6 k) : weightedPolyPhase (fun _ => ζ₀) α = polyPhase ζ₀ α := by
  unfold weightedPolyPhase polyPhase; rw [Fin.prod_univ_three, ← zpow_add₀ hζ₀, ← zpow_add₀ hζ₀, (deg_eq_sum_count α).1, (deg_eq_sum_count α).2, Fin.sum_univ_three, Fin.sum_univ_three]; congr 1; push_cast; ring

/-- Weighted `Spin(6) × U(1)` action on chiral polynomial spinors `P_k(ℂ³) ⊗ Δ₆^±`. -/
def weightedActionChiral (s : Bool) (ζ : Fin 3 → ℂ) (u : ℂ) (k : ℕ) : PolySpinorChiral s k →ₗ[ℂ] PolySpinorChiral s k where
  toFun f p := (u * weightedPolyPhase ζ p.1 * weightedSpinPhase ζ p.2.val) * f p
  map_add' _ _ := by ext p; simp [mul_add]
  map_smul' _ _ := by ext p; simp [mul_left_comm]
theorem weightedActionChiral_const {ζ₀ : ℂ} (hζ₀ : ζ₀ ≠ 0) (s : Bool) (u : ℂ) (k : ℕ) : weightedActionChiral s (fun _ => ζ₀) u k = actionChiral s ζ₀ u k := by
  ext f p; simp only [weightedActionChiral, actionChiral, weightedPolyPhase_const hζ₀, weightedSpinPhase_const]
private lemma fCreate3_support {j : Fin 3} {a b : Fock3} (h : fCreate3 j a b ≠ 0) : b j = false ∧ a = Function.update b j true := by
  have ha : a = ![a 0, a 1, a 2] := by funext i; fin_cases i <;> rfl
  have hb : b = ![b 0, b 1, b 2] := by funext i; fin_cases i <;> rfl
  rw [ha, hb] at h ⊢; revert h
  generalize a 0 = a0; generalize a 1 = a1; generalize a 2 = a2; generalize b 0 = b0; generalize b 1 = b1; generalize b 2 = b2
  intro h; by_contra hc; exact h <| by
    fin_cases j <;> cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;>
      first | exact absurd (by decide) hc | exact Int.cast_zero
private lemma fAnnih3_support {j : Fin 3} {a b : Fock3} (h : fAnnih3 j a b ≠ 0) : b j = true ∧ a = Function.update b j false := by
  rw [fAnnih3_eq_transpose, Matrix.transpose_apply] at h; obtain ⟨ha, hba⟩ := fCreate3_support h
  refine ⟨by rw [hba]; simp, funext fun i => ?_⟩
  by_cases hi : i = j; · subst hi; simp [ha]
  · rw [hba]; simp [hi]
private lemma diracChiral_apply (s : Bool) (k : ℕ) (f : PolySpinorChiral s (k + 1)) (p : MultiIdx6 k × Chiral3 (!s)) :
    diracChiral s k f p = ∑ j : Fin 3,
      ((∑ b : Fock3, fCreate3 j p.2.val b * (((p.1.1.count (Sum.inr j) + 1 : ℕ) : ℂ) * if h : decide (Even (hammingWeight3 b)) = s then f (Sum.inr j ::ₛ p.1, ⟨b, h⟩) else 0)) +
       (∑ b : Fock3, fAnnih3 j p.2.val b * (((p.1.1.count (Sum.inl j) + 1 : ℕ) : ℂ) * if h : decide (Even (hammingWeight3 b)) = s then f (Sum.inl j ::ₛ p.1, ⟨b, h⟩) else 0))) := by
  change (diracOp k _) (p.1, p.2.val) = _; rw [diracOp]; simp only [LinearMap.sum_apply, LinearMap.add_apply, LinearMap.comp_apply, Finset.sum_apply, Pi.add_apply]; rfl

/-- Exact Dirac equivariance for the weighted `Spin(6) × U(1)` action. -/
theorem diracChiral_weighted_equivariant (s : Bool) {ζ : Fin 3 → ℂ} (hζ : ∀ i, ζ i ≠ 0) (u : ℂ) (k : ℕ) :
    (diracChiral s k).comp (weightedActionChiral s ζ u (k + 1)) = (weightedActionChiral (!s) ζ u k).comp (diracChiral s k) := by
  refine LinearMap.ext fun f => funext fun p => ?_; simp only [LinearMap.comp_apply]; rw [diracChiral_apply]
  change _ = (u * weightedPolyPhase ζ p.1 * weightedSpinPhase ζ p.2.val) * diracChiral s k f p; rw [diracChiral_apply, Finset.mul_sum]
  have hstep : ∀ (M : Matrix Fock3 Fock3 ℂ) (μ : Fin 3 ⊕ Fin 3)
      (_ : ∀ b, M p.2.val b ≠ 0 → weightedPolyPhase ζ (μ ::ₛ p.1) * weightedSpinPhase ζ b = weightedPolyPhase ζ p.1 * weightedSpinPhase ζ p.2.val),
      ∑ b : Fock3, M p.2.val b * (((p.1.1.count μ + 1 : ℕ) : ℂ) * if h : decide (Even (hammingWeight3 b)) = s then weightedActionChiral s ζ u (k + 1) f (μ ::ₛ p.1, ⟨b, h⟩) else 0) =
      (u * weightedPolyPhase ζ p.1 * weightedSpinPhase ζ p.2.val) * ∑ b : Fock3, M p.2.val b * (((p.1.1.count μ + 1 : ℕ) : ℂ) * if h : decide (Even (hammingWeight3 b)) = s then f (μ ::ₛ p.1, ⟨b, h⟩) else 0) := fun M μ hM => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h0 : M p.2.val b = 0; · simp [h0]
    · split_ifs with hs; · simp only [weightedActionChiral, LinearMap.coe_mk, AddHom.coe_mk]; linear_combination (M p.2.val b * ((p.1.1.count μ + 1 : ℕ) : ℂ) * u * f (μ ::ₛ p.1, ⟨b, hs⟩)) * hM b h0
      · simp
  have hcnt : ∀ (μ ν : Fin 3 ⊕ Fin 3), (μ ::ₛ p.1).1.count ν = (if ν = μ then 1 else 0) + p.1.1.count ν := fun μ ν => by
    change Multiset.count ν (μ ::ₘ p.1.1) = _; rw [Multiset.count_cons]; split_ifs <;> omega
  refine Finset.sum_congr rfl fun j _ => ?_; rw [mul_add]; congr 1
  · refine hstep (fCreate3 j) (Sum.inr j) fun b h0 => ?_; obtain ⟨hbj, ha⟩ := fCreate3_support h0
    unfold weightedPolyPhase weightedSpinPhase; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_; rw [← zpow_add₀ (hζ i), ← zpow_add₀ (hζ i), hcnt, hcnt]; congr 1
    by_cases hij : i = j; · subst hij; simp [hbj, ha]; ring
    · simp [ha, hij]
  · refine hstep (fAnnih3 j) (Sum.inl j) fun b h0 => ?_; obtain ⟨hbj, ha⟩ := fAnnih3_support h0
    unfold weightedPolyPhase weightedSpinPhase; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_; rw [← zpow_add₀ (hζ i), ← zpow_add₀ (hζ i), hcnt, hcnt]; congr 1
    by_cases hij : i = j; · subst hij; simp [hbj, ha]; ring
    · simp [ha, hij]

private lemma diracChiral_weighted_ker_inv (s : Bool) {ζ : Fin 3 → ℂ} (hζ : ∀ i, ζ i ≠ 0) (u : ℂ) (k : ℕ) :
    ∀ x ∈ LinearMap.ker (diracChiral s k), weightedActionChiral s ζ u (k + 1) x ∈ LinearMap.ker (diracChiral s k) := fun x hx => by
  change diracChiral s k (weightedActionChiral s ζ u (k + 1) x) = 0
  have heq := LinearMap.congr_fun (diracChiral_weighted_equivariant s hζ u k) x; simp only [LinearMap.comp_apply] at heq; rw [heq, hx, map_zero]
/-- Restricted weighted `Spin(6) × U(1)` action on harmonic spinors `K_k^±`. -/
def weightedHarmAction (s : Bool) {ζ : Fin 3 → ℂ} (hζ : ∀ i, ζ i ≠ 0) (u : ℂ) : (k : ℕ) → harmSpinor s k →ₗ[ℂ] harmSpinor s k
  | 0 => (weightedActionChiral s ζ u 0).restrict (fun _ _ => trivial)
  | k + 1 => (weightedActionChiral s ζ u (k + 1)).restrict (diracChiral_weighted_ker_inv s hζ u k)
theorem weightedHarmAction_const {ζ₀ : ℂ} (hζ₀ : ζ₀ ≠ 0) (s : Bool) (u : ℂ) (k : ℕ) : weightedHarmAction s (fun _ => hζ₀) u k = harmAction s hζ₀ u k := by
  cases k <;> (refine LinearMap.ext fun ⟨x, hx⟩ => Subtype.ext <| funext fun p => ?_; change weightedActionChiral s (fun _ => ζ₀) u _ x p = actionChiral s ζ₀ u _ x p; rw [weightedActionChiral_const hζ₀])
/-- Raising `weightedHarmAction` to the `n`th power raises all phases to the `n`th power. -/
theorem weightedHarmAction_pow (s : Bool) {ζ : Fin 3 → ℂ} (hζ : ∀ i, ζ i ≠ 0) (u : ℂ) (k n : ℕ) :
    weightedHarmAction s hζ u k ^ n = weightedHarmAction s (fun i => pow_ne_zero n (hζ i)) (u ^ n) k := by
  have hzpow : ∀ (e : Fin 3 → ℤ) (m : ℕ), (∏ i : Fin 3, (ζ i) ^ e i) ^ m = ∏ i : Fin 3, ((ζ i) ^ m) ^ e i := fun e m => by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => by rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (ζ i) m, ← zpow_mul, mul_comm]
  induction n with
  | zero => cases k <;> (refine LinearMap.ext fun ⟨x, hx⟩ => Subtype.ext <| funext fun p => ?_; simp [weightedHarmAction, weightedActionChiral, weightedPolyPhase, weightedSpinPhase])
  | succ n ih => rw [pow_succ, ih]; cases k <;> (refine LinearMap.ext fun ⟨x, hx⟩ => Subtype.ext <| funext fun p => ?_; change (u ^ n * weightedPolyPhase (fun i => (ζ i) ^ n) p.1 * weightedSpinPhase (fun i => (ζ i) ^ n) p.2.val) * ((u * weightedPolyPhase ζ p.1 * weightedSpinPhase ζ p.2.val) * x p) = (u ^ (n + 1) * weightedPolyPhase (fun i => (ζ i) ^ (n + 1)) p.1 * weightedSpinPhase (fun i => (ζ i) ^ (n + 1)) p.2.val) * x p; unfold weightedPolyPhase weightedSpinPhase; dsimp only; rw [← hzpow _ n, ← hzpow _ (n + 1), ← hzpow _ n, ← hzpow _ (n + 1), pow_succ, pow_succ, pow_succ]; ring)
/-- The weighted action factors through `ℤ_m` whenever `(ζᵢ)^{2m} = 1` and `u^m ∏ᵢ ζᵢ^m = 1`. -/
theorem weightedHarmAction_pow_eq_one {m : ℕ} {ζ : Fin 3 → ℂ} (hζ : ∀ i, ζ i ≠ 0) {u : ℂ}
    (h2m : ∀ i : Fin 3, (ζ i) ^ (2 * m) = 1) (hspin : u ^ m * ∏ i : Fin 3, (ζ i) ^ m = 1) (s : Bool) (k : ℕ) :
    weightedHarmAction s hζ u k ^ m = 1 := by
  rw [weightedHarmAction_pow]
  have h1 : ∀ (α : MultiIdx6 k) (b : Fock3), u ^ m * weightedPolyPhase (fun i => (ζ i) ^ m) α * weightedSpinPhase (fun i => (ζ i) ^ m) b = 1 := fun α b => by
    have hp : weightedPolyPhase (fun i => (ζ i) ^ m) α = 1 := Finset.prod_eq_one fun i _ => by
      dsimp only; rw [← zpow_natCast (ζ i) m, ← zpow_mul, show (m : ℤ) * (2 * ((α.1.count (Sum.inl i) : ℤ) - (α.1.count (Sum.inr i) : ℤ))) = ((2 * m : ℕ) : ℤ) * ((α.1.count (Sum.inl i) : ℤ) - (α.1.count (Sum.inr i) : ℤ)) by push_cast; ring, zpow_mul, zpow_natCast, h2m i, one_zpow]
    have hs : weightedSpinPhase (fun i => (ζ i) ^ m) b = ∏ i : Fin 3, (ζ i) ^ m := Finset.prod_congr rfl fun i _ => by
      have hinv : ((ζ i) ^ m)⁻¹ = (ζ i) ^ m := mul_left_cancel₀ (pow_ne_zero m (hζ i)) <| by rw [mul_inv_cancel₀ (pow_ne_zero m (hζ i)), ← sq, ← pow_mul, mul_comm, h2m i]
      cases b i <;> simp [hinv]
    rw [hp, mul_one, hs, hspin]
  cases k <;> (refine LinearMap.ext fun ⟨x, hx⟩ => Subtype.ext <| funext fun p => ?_; change (u ^ m * weightedPolyPhase (fun i => (ζ i) ^ m) p.1 * weightedSpinPhase (fun i => (ζ i) ^ m) p.2.val) * x p = x p; rw [h1 p.1 p.2.val, one_mul])

/-! ### 2. Equivariant Trace Asymmetry & 6-Variable Generating Series -/

private lemma trace_ker_add_codomain {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W] (D : V →ₗ[ℂ] W) (hD : Function.Surjective D)
    (TV : V →ₗ[ℂ] V) (TW : W →ₗ[ℂ] W) (hcomm : D.comp TV = TW.comp D) (hinv : ∀ x ∈ LinearMap.ker D, TV x ∈ LinearMap.ker D) :
    LinearMap.trace ℂ (LinearMap.ker D) (TV.restrict hinv) + LinearMap.trace ℂ W TW = LinearMap.trace ℂ V TV := by
  obtain ⟨s, hs⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hD)
  have hsy : ∀ y : W, D (s y) = y := fun y => by simpa using LinearMap.congr_fun hs y
  let e : (LinearMap.ker D × W) ≃ₗ[ℂ] V :=
    { toFun := fun p => p.1.1 + s p.2, invFun := fun v => (⟨v - s (D v), by rw [LinearMap.mem_ker, map_sub, hsy, sub_self]⟩, D v),
      left_inv := fun ⟨⟨x, hx⟩, y⟩ => by rw [LinearMap.mem_ker] at hx; exact Prod.ext (Subtype.ext (by simp [hx, hsy])) (by simp [hx, hsy]),
      right_inv := fun _ => by simp, map_add' := fun _ _ => by simp; abel, map_smul' := fun _ _ => by simp }
  rw [(LinearMap.trace_conj' TV e.symm).symm]; let bK := Module.finBasis ℂ (LinearMap.ker D); let bW := Module.finBasis ℂ W
  rw [LinearMap.trace_eq_matrix_trace ℂ (bK.prod bW), LinearMap.trace_eq_matrix_trace ℂ bK, LinearMap.trace_eq_matrix_trace ℂ bW,
    Matrix.trace, Matrix.trace, Matrix.trace, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · have hD0 : D (TV (bK i).1) = 0 := hinv _ (bK i).2
    simp [Matrix.diag, LinearMap.toMatrix_apply, LinearEquiv.conj_apply, Module.Basis.prod_repr_inl,
      show e (bK i, 0) = (bK i).1 by simp [e], show (e.symm (TV (bK i).1)).1 = TV.restrict hinv (bK i) from Subtype.ext (by simp [e, hD0])]
  · have hDs : D (TV (s (bW j))) = TW (bW j) := by have h1 := LinearMap.congr_fun hcomm (s (bW j)); simp only [LinearMap.comp_apply] at h1; rw [h1, hsy]
    simp [Matrix.diag, LinearMap.toMatrix_apply, LinearEquiv.conj_apply, e, hDs, Module.Basis.prod_repr_inr]

/-- Exact weighted equivariant trace asymmetry on harmonic spinors `K_k^±`. -/
theorem trace_weightedHarmAction_asymmetry {ζ : Fin 3 → ℂ} (hζ : ∀ i, ζ i ≠ 0) (u : ℂ) (k : ℕ) :
    LinearMap.trace ℂ (harmSpinor false k) (weightedHarmAction false hζ u k) -
      LinearMap.trace ℂ (harmSpinor true k) (weightedHarmAction true hζ u k) =
      (weightedPolyTrace ζ k + (match k with | 0 => 0 | k' + 1 => weightedPolyTrace ζ k')) * (u * ∏ i : Fin 3, ((ζ i)⁻¹ - ζ i)) := by
  have htr : ∀ (s : Bool) (m : ℕ), LinearMap.trace ℂ (PolySpinorChiral s m) (weightedActionChiral s ζ u m) =
      u * weightedPolyTrace ζ m * ∑ b : Chiral3 s, weightedSpinPhase ζ b.val := fun s m => by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (MultiIdx6 m × Chiral3 s))]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, weightedActionChiral,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ↓reduceIte, mul_one, Fintype.sum_prod_type, weightedPolyTrace]
    simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum]
  cases k with
  | zero =>
    have h0 : ∀ s : Bool, LinearMap.trace ℂ (harmSpinor s 0) (weightedHarmAction s hζ u 0) = LinearMap.trace ℂ (PolySpinorChiral s 0) (weightedActionChiral s ζ u 0) := fun s => by
      have hc : (Submodule.topEquiv (R := ℂ) (M := PolySpinorChiral s 0)).symm.conj (weightedActionChiral s ζ u 0) = weightedHarmAction s hζ u 0 := LinearMap.ext fun _ => rfl
      change LinearMap.trace ℂ (⊤ : Submodule ℂ (PolySpinorChiral s 0)) (weightedHarmAction s hζ u 0) = _; rw [← hc, LinearMap.trace_conj']
    rw [h0 false, h0 true, htr, htr, add_zero, ← weightedSpinPhase_supertrace ζ]; ring
  | succ k =>
    have hP := trace_ker_add_codomain (diracChiral true k) (diracChiral_surjective true k) (weightedActionChiral true ζ u (k + 1)) (weightedActionChiral false ζ u k) (diracChiral_weighted_equivariant true hζ u k) (diracChiral_weighted_ker_inv true hζ u k)
    have hN := trace_ker_add_codomain (diracChiral false k) (diracChiral_surjective false k) (weightedActionChiral false ζ u (k + 1)) (weightedActionChiral true ζ u k) (diracChiral_weighted_equivariant false hζ u k) (diracChiral_weighted_ker_inv false hζ u k)
    change LinearMap.trace ℂ (harmSpinor true (k + 1)) (weightedHarmAction true hζ u (k + 1)) + LinearMap.trace ℂ (PolySpinorChiral false k) (weightedActionChiral false ζ u k) = _ at hP
    change LinearMap.trace ℂ (harmSpinor false (k + 1)) (weightedHarmAction false hζ u (k + 1)) + LinearMap.trace ℂ (PolySpinorChiral true k) (weightedActionChiral true ζ u k) = _ at hN
    rw [htr, htr] at hP hN
    rw [show LinearMap.trace ℂ (harmSpinor false (k + 1)) (weightedHarmAction false hζ u (k + 1)) - LinearMap.trace ℂ (harmSpinor true (k + 1)) (weightedHarmAction true hζ u (k + 1)) =
        (weightedPolyTrace ζ (k + 1) + weightedPolyTrace ζ k) * (u * ((∑ b : Chiral3 false, weightedSpinPhase ζ b.val) - ∑ b : Chiral3 true, weightedSpinPhase ζ b.val)) by linear_combination hN - hP, weightedSpinPhase_supertrace ζ]
private def symProdSum (n : ℕ) (w : Fin n → ℂ) (k : ℕ) : ℂ :=
  ∑ f ∈ (Fintype.piFinset fun _ : Fin n => Finset.range (k + 1)).filter (fun f => ∑ i, f i = k), ∏ i : Fin n, (w i) ^ (f i)
private lemma symProdSum_succ (n : ℕ) (w : Fin (n + 1) → ℂ) (k : ℕ) :
    symProdSum (n + 1) w k = ∑ j ∈ Finset.range (k + 1), (w 0) ^ j * symProdSum n (fun i => w i.succ) (k - j) := by
  unfold symProdSum; rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin (n + 1) → ℕ => f 0) (t := Finset.range (k + 1))
    fun f hf => by have := (Finset.mem_filter.mp hf).2; rw [Fin.sum_univ_succ] at this; exact Finset.mem_range.mpr (by omega)]
  refine Finset.sum_congr rfl fun j hj => ?_; have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Finset.mul_sum]; refine Finset.sum_bij (fun f _ => fun i : Fin n => f i.succ) ?_ ?_ ?_ ?_
  · intro f hf; have hf1 := Finset.mem_filter.mp hf; have hsum := (Finset.mem_filter.mp hf1.1).2; rw [Fin.sum_univ_succ, hf1.2] at hsum
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, by dsimp only; omega⟩
    have := Finset.single_le_sum (f := fun l : Fin n => f l.succ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
  · intro _ h₁ _ h₂ heq; funext i; refine Fin.cases ?_ (fun l => congrFun heq l) i; rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
  · intro g hg; have hg1 := Finset.mem_filter.mp hg
    refine ⟨Fin.cons j g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩, rfl⟩, funext fun _ => rfl⟩
    · intro i; refine Fin.cases (by simp only [Fin.cons_zero]; exact Finset.mem_range.mpr (by omega)) (fun l => by
        simp only [Fin.cons_succ]; have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hg1.1 l); exact Finset.mem_range.mpr (by omega)) i
    · rw [Fin.sum_univ_succ]; simp [hg1.2]; omega
  · intro f hf; rw [Fin.prod_univ_succ, (Finset.mem_filter.mp hf).2]
private lemma hasSum_symProdSum : ∀ (n : ℕ) (w : Fin n → ℂ), (∀ i, ‖w i‖ < 1) →
    HasSum (fun k => symProdSum n w k) (∏ i : Fin n, (1 - w i)⁻¹) ∧ Summable (fun k => ‖symProdSum n w k‖)
  | 0, w, _ => by
    have h0 : ∀ k, symProdSum 0 w k = if k = 0 then (1 : ℂ) else 0 := fun k => by unfold symProdSum; cases k <;> simp
    exact ⟨by simpa [h0] using hasSum_ite_eq 0 (1 : ℂ), by simpa [show ∀ k, ‖symProdSum 0 w k‖ = if k = 0 then (1 : ℝ) else 0 from fun k => by rw [h0 k]; split_ifs <;> simp] using (hasSum_ite_eq 0 (1 : ℝ)).summable⟩
  | n + 1, w, hw => by
    obtain ⟨ihSum, ihNorm⟩ := hasSum_symProdSum n (fun i => w i.succ) (fun i => hw i.succ)
    have h0n : Summable fun k : ℕ => ‖(w 0) ^ k‖ := by simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg (w 0)) (hw 0)
    have hconv := hasSum_sum_range_mul_of_summable_norm h0n ihNorm
    rw [(hasSum_geometric_of_norm_lt_one (hw 0)).tsum_eq, ihSum.tsum_eq, ← Fin.prod_univ_succ (f := fun i => (1 - w i)⁻¹)] at hconv
    exact ⟨hconv.congr_fun fun k => symProdSum_succ n w k, (summable_norm_sum_mul_range_of_summable_norm h0n ihNorm).congr fun k => by rw [symProdSum_succ n w k]⟩
private lemma sum_count_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι] (m : Multiset ι) : ∑ x : ι, m.count x = m.card := by
  induction m using Multiset.induction_on with | empty => simp | cons _ _ _ => simp
private def coordPhase (ζ : Fin 3 → ℂ) : Fin 3 ⊕ Fin 3 → ℂ | Sum.inl i => (ζ i) ^ 2 | Sum.inr i => ((ζ i)⁻¹) ^ 2
private lemma weightedPolyTrace_mul_pow_eq_symProdSum {ζ : Fin 3 → ℂ} (hζ : ∀ i, ζ i ≠ 0) (t : ℝ) (k : ℕ) :
    weightedPolyTrace ζ k * (t : ℂ) ^ k = symProdSum 6 (fun i => coordPhase ζ ((finSumFinEquiv (m := 3) (n := 3)).symm i) * (t : ℂ)) k := by
  unfold weightedPolyTrace symProdSum; rw [Finset.sum_mul]; let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  refine Finset.sum_bij (fun α _ => fun i : Fin 6 => α.1.count (e.symm i)) ?_ ?_ ?_ ?_
  · intro α _; have hcard : ∑ i : Fin 6, α.1.count (e.symm i) = k := by rw [Fintype.sum_equiv e.symm _ (fun μ => α.1.count μ) (fun _ => rfl), sum_count_eq_card, α.2]
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, hcard⟩
    have := Finset.single_le_sum (f := fun l : Fin 6 => α.1.count (e.symm l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
  · intro _ _ _ _ heq; exact Subtype.ext <| Multiset.ext.mpr fun μ => by simpa [e.symm_apply_apply] using congrFun heq (e μ)
  · intro f hf; let m : Multiset (Fin 3 ⊕ Fin 3) := ∑ i : Fin 6, Multiset.replicate (f i) (e.symm i)
    refine ⟨⟨m, by simp [m, (Finset.mem_filter.mp hf).2]⟩, Finset.mem_univ _, funext fun i => ?_⟩
    simp only [m, Multiset.count_sum', Multiset.count_replicate]
    rw [Finset.sum_eq_single i (fun l _ hli => by simp [show e.symm l ≠ e.symm i from fun h => hli (e.symm.injective h)]) (fun h => absurd (Finset.mem_univ i) h)]; simp
  · intro α _; have hcard : ∑ i : Fin 6, α.1.count (e.symm i) = k := by rw [Fintype.sum_equiv e.symm _ (fun μ => α.1.count μ) (fun _ => rfl), sum_count_eq_card, α.2]
    simp_rw [mul_pow]; rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hcard]; congr 1
    rw [Fintype.prod_equiv e.symm _ (fun μ => coordPhase ζ μ ^ α.1.count μ) (fun _ => rfl), Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    unfold weightedPolyPhase; refine Finset.prod_congr rfl fun i _ => ?_; simp only [coordPhase]
    rw [inv_pow, ← zpow_natCast (ζ i) 2, ← zpow_natCast, ← zpow_neg, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ (hζ i)]; congr 1; ring
/-- Rational generating function for the weighted equivariant trace asymmetry on `S⁵`. -/
def weightedEqAsymTerm (ζ : Fin 3 → ℂ) (u : ℂ) (t : ℝ) : ℂ :=
  u * (1 + (t : ℂ)) * (∏ i : Fin 3, ((ζ i)⁻¹ - ζ i)) / ∏ i : Fin 3, ((1 - (ζ i) ^ 2 * (t : ℂ)) * (1 - ((ζ i)⁻¹) ^ 2 * (t : ℂ)))
theorem weightedEqAsymTerm_const (ζ₀ u : ℂ) (t : ℝ) : weightedEqAsymTerm (fun _ => ζ₀) u t = eqAsymTerm ζ₀ u t := by
  unfold weightedEqAsymTerm eqAsymTerm; simp only [Fin.prod_univ_three]; ring
theorem weightedEqAsymTerm_at_one {ζ : Fin 3 → ℂ} (hζ : ∀ i, ζ i ≠ 0) (hfree : ∀ i, (ζ i) ^ 2 ≠ 1) (u : ℂ) :
    weightedEqAsymTerm ζ u 1 = -2 * u / ∏ i : Fin 3, ((ζ i)⁻¹ - ζ i) := by
  have hPne : ∏ i : Fin 3, ((ζ i)⁻¹ - ζ i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ h => hfree i <| by
    have h2 := congrArg (· * ζ i) (sub_eq_zero.mp h); rw [inv_mul_cancel₀ (hζ i), ← sq] at h2; exact h2.symm
  have hden : ∏ i : Fin 3, ((1 - (ζ i) ^ 2 * (1 : ℂ)) * (1 - ((ζ i)⁻¹) ^ 2 * (1 : ℂ))) = -((∏ i : Fin 3, ((ζ i)⁻¹ - ζ i)) ^ 2) := by
    simp_rw [show ∀ i : Fin 3, (1 - (ζ i) ^ 2 * (1 : ℂ)) * (1 - ((ζ i)⁻¹) ^ 2 * (1 : ℂ)) = -(((ζ i)⁻¹ - ζ i) ^ 2) from fun i => by have hi := hζ i; field_simp [hi]; ring, Fin.prod_univ_three]; ring
  unfold weightedEqAsymTerm; simp only [Complex.ofReal_one]; rw [hden]; exact (div_eq_div_iff (neg_ne_zero.mpr (pow_ne_zero 2 hPne)) hPne).2 (by ring)
private lemma weighted_phase_ne_zero {ζ : Fin 3 → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1) : ∀ i, ζ i ≠ 0 := fun i => norm_ne_zero_iff.mp (by rw [hζ i]; exact one_ne_zero)

/-- Exact generating series for the weighted equivariant trace asymmetry (`|t| < 1`). -/
theorem hasSum_weighted_equivariant_asymmetry {ζ : Fin 3 → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1) (u : ℂ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ => (LinearMap.trace ℂ (harmSpinor false k) (weightedHarmAction false (weighted_phase_ne_zero hζ) u k) -
        LinearMap.trace ℂ (harmSpinor true k) (weightedHarmAction true (weighted_phase_ne_zero hζ) u k)) * (t : ℂ) ^ k)
      (weightedEqAsymTerm ζ u t) := by
  have hζ0 := weighted_phase_ne_zero hζ
  let w : Fin 6 → ℂ := fun i => coordPhase ζ ((finSumFinEquiv (m := 3) (n := 3)).symm i) * (t : ℂ)
  have hw : ∀ i : Fin 6, ‖w i‖ < 1 := fun i => by
    simp only [w, norm_mul, Complex.norm_real]
    have hc : ‖coordPhase ζ ((finSumFinEquiv (m := 3) (n := 3)).symm i)‖ = 1 := by
      cases (finSumFinEquiv (m := 3) (n := 3)).symm i with | inl j => simp [coordPhase, hζ j] | inr j => simp [coordPhase, hζ j]
    rw [hc, one_mul]; exact ht
  have hprod_eq : (∏ i : Fin 6, (1 - w i)⁻¹) = (∏ i : Fin 3, ((1 - (ζ i) ^ 2 * (t : ℂ)) * (1 - ((ζ i)⁻¹) ^ 2 * (t : ℂ))))⁻¹ := by
    rw [Fintype.prod_equiv (finSumFinEquiv (m := 3) (n := 3)).symm _ (fun μ => (1 - coordPhase ζ μ * (t : ℂ))⁻¹) (fun _ => rfl),
      Fintype.prod_sum_type, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => by simp [coordPhase]; ring
  have hP : HasSum (fun k : ℕ => weightedPolyTrace ζ k * (t : ℂ) ^ k)
      (∏ i : Fin 3, ((1 - (ζ i) ^ 2 * (t : ℂ)) * (1 - ((ζ i)⁻¹) ^ 2 * (t : ℂ))))⁻¹ := by
    have hS := (hasSum_symProdSum 6 w hw).1; rw [hprod_eq] at hS
    exact hS.congr_fun fun k => weightedPolyTrace_mul_pow_eq_symProdSum hζ0 t k
  have hPshift : HasSum (fun k : ℕ => (match k with | 0 => 0 | k' + 1 => weightedPolyTrace ζ k') * (t : ℂ) ^ k)
      ((t : ℂ) * (∏ i : Fin 3, ((1 - (ζ i) ^ 2 * (t : ℂ)) * (1 - ((ζ i)⁻¹) ^ 2 * (t : ℂ))))⁻¹) := by
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, zero_mul, sub_zero]
    exact (hP.mul_left (t : ℂ)).congr_fun fun k => by rw [pow_succ']; ring
  have hsum := (hP.add hPshift).mul_right (u * ∏ i : Fin 3, ((ζ i)⁻¹ - ζ i))
  rw [show ((∏ i : Fin 3, ((1 - (ζ i) ^ 2 * (t : ℂ)) * (1 - ((ζ i)⁻¹) ^ 2 * (t : ℂ))))⁻¹ +
      (t : ℂ) * (∏ i : Fin 3, ((1 - (ζ i) ^ 2 * (t : ℂ)) * (1 - ((ζ i)⁻¹) ^ 2 * (t : ℂ))))⁻¹) *
      (u * ∏ i : Fin 3, ((ζ i)⁻¹ - ζ i)) = weightedEqAsymTerm ζ u t by unfold weightedEqAsymTerm; rw [div_eq_mul_inv]; ring] at hsum
  exact hsum.congr_fun fun k => by rw [trace_weightedHarmAction_asymmetry hζ0 u k]; ring

/-! ### 3. Cyclic Quotient Multiplicity Series, Abel Limit & Donnelly Formula -/

/-- Projected multiplicity, finite generating function, and Abel series for the weighted cyclic quotient. -/
def weightedLens5DMultiplicity (s : Bool) {ζ : Fin 3 → ℂ} (hζ : ∀ i, ζ i ≠ 0) (u : ℂ) (k : ℕ) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (weightedHarmAction s hζ u k - 1))
def weightedLens5DGeneratingFn (m : ℕ) (ζ : Fin 3 → ℂ) (u : ℂ) (t : ℝ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 m, weightedEqAsymTerm (fun i => (ζ i) ^ j) (u ^ j) t
def weightedLens5DAbelSeries {ζ : Fin 3 → ℂ} (hζ : ∀ i, ζ i ≠ 0) (u : ℂ) (t : ℝ) : ℂ :=
  ∑' k : ℕ, ((weightedLens5DMultiplicity false hζ u k : ℂ) - weightedLens5DMultiplicity true hζ u k) * (t : ℂ) ^ k

theorem weightedLens5DAbelSeries_const {ζ₀ : ℂ} (hζ₀ : ζ₀ ≠ 0) (u : ℂ) (t : ℝ) :
    weightedLens5DAbelSeries (ζ := fun _ => ζ₀) (fun _ => hζ₀) u t = homogeneousLensSpace5DAbelSeries hζ₀ u t := by
  unfold weightedLens5DAbelSeries homogeneousLensSpace5DAbelSeries weightedLens5DMultiplicity homogeneousLensSpace5DMultiplicity
  congr 1; funext k; rw [weightedHarmAction_const hζ₀ false u k, weightedHarmAction_const hζ₀ true u k]

/-- The projected multiplicity series equals the cyclic average of nonidentity equivariant terms. -/
theorem hasSum_weightedLens5D {m : ℕ} (hm : 0 < m) {ζ : Fin 3 → ℂ} {u : ℂ}
    (hζ : ∀ i, ‖ζ i‖ = 1) (h2m : ∀ i : Fin 3, (ζ i) ^ (2 * m) = 1) (hspin : u ^ m * ∏ i : Fin 3, (ζ i) ^ m = 1)
    {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ => ((weightedLens5DMultiplicity false (weighted_phase_ne_zero hζ) u k : ℂ) -
        weightedLens5DMultiplicity true (weighted_phase_ne_zero hζ) u k) * (t : ℂ) ^ k)
      (weightedLens5DGeneratingFn m ζ u t) := by
  have hζ0 := weighted_phase_ne_zero hζ
  have heach (j : ℕ) := hasSum_weighted_equivariant_asymmetry
    (ζ := fun i => (ζ i) ^ j) (fun i => by rw [norm_pow, hζ i, one_pow]) (u ^ j) ht
  refine ((hasSum_sum (s := Finset.Ico 1 m) fun j _ => heach j).mul_left (m : ℂ)⁻¹).congr_fun fun k => ?_
  simp only [weightedLens5DMultiplicity]
  rw [finrank_invariant_eq_reynolds_trace hm _ (weightedHarmAction_pow_eq_one hζ0 h2m hspin false k),
    finrank_invariant_eq_reynolds_trace hm _ (weightedHarmAction_pow_eq_one hζ0 h2m hspin true k),
    ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_range_eq_add_Ico _ hm, pow_zero, pow_zero,
    LinearMap.trace_one, LinearMap.trace_one, finrank_harmSpinor, finrank_harmSpinor, sub_self, zero_add, mul_assoc, Finset.sum_mul]
  exact congrArg ((m : ℂ)⁻¹ * ·) <| Finset.sum_congr rfl fun j _ => by rw [weightedHarmAction_pow, weightedHarmAction_pow]

/-- Exact Abel limit `t → 1⁻` for any free weighted cyclic action on `S⁵`. -/
theorem weightedLens5D_abel_limit {m : ℕ} (hm : 2 ≤ m) {ζ : Fin 3 → ℂ} {u : ℂ}
    (hζ : ∀ i, ‖ζ i‖ = 1) (h2m : ∀ i : Fin 3, (ζ i) ^ (2 * m) = 1)
    (hspin : u ^ m * ∏ i : Fin 3, (ζ i) ^ m = 1) (hfree : ∀ j ∈ Finset.Ico 1 m, ∀ i : Fin 3, ((ζ i) ^ j) ^ 2 ≠ 1) :
    Tendsto (weightedLens5DAbelSeries (weighted_phase_ne_zero hζ) u) (𝓝[<] (1 : ℝ))
      (𝓝 ((m : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 m, (-2 * u ^ j / ∏ i : Fin 3, (((ζ i) ^ j)⁻¹ - (ζ i) ^ j)))) := by
  have hζ0 := weighted_phase_ne_zero hζ
  have hEq : weightedLens5DAbelSeries hζ0 u =ᶠ[𝓝[<] (1 : ℝ)] weightedLens5DGeneratingFn m ζ u := by
    filter_upwards [(eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht0 ht1
    exact (hasSum_weightedLens5D (by omega) hζ h2m hspin (abs_lt.mpr ⟨by linarith, ht1⟩)).tsum_eq
  rw [tendsto_congr' hEq]
  have hterm (j : ℕ) (hj : j ∈ Finset.Ico 1 m) : ContinuousAt (weightedEqAsymTerm (fun i => (ζ i) ^ j) (u ^ j)) (1 : ℝ) := by
    unfold weightedEqAsymTerm; apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_; have hp := hfree j hj i
      simpa using mul_ne_zero (sub_ne_zero.mpr hp.symm)
        (sub_ne_zero.mpr (show (1 : ℂ) ≠ (((ζ i) ^ j)⁻¹) ^ 2 from fun h => hp (inv_eq_one.mp (by rw [← inv_pow, ← h]))))
  have hlim : Tendsto (weightedLens5DGeneratingFn m ζ u) (𝓝[<] (1 : ℝ))
      (𝓝 ((m : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 m, weightedEqAsymTerm (fun i => (ζ i) ^ j) (u ^ j) 1)) :=
    (tendsto_finsetSum (Finset.Ico 1 m) fun j hj => (hterm j hj).tendsto.mono_left nhdsWithin_le_nhds).const_mul (m : ℂ)⁻¹
  rwa [show (m : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 m, weightedEqAsymTerm (fun i => (ζ i) ^ j) (u ^ j) 1 =
      (m : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 m, (-2 * u ^ j / ∏ i : Fin 3, (((ζ i) ^ j)⁻¹ - (ζ i) ^ j)) from
    congrArg ((m : ℂ)⁻¹ * ·) <| Finset.sum_congr rfl fun j hj =>
      weightedEqAsymTerm_at_one (fun i => pow_ne_zero j (hζ0 i)) (hfree j hj) (u ^ j)] at hlim

/-- Half-angle phase `exp(i π a / m)` and real trigonometric Donnelly `η`-invariant formula. -/
def lens5DHalfAngle (m : ℕ) (a : ℤ) : ℂ := Complex.exp (((a : ℂ) * Real.pi / (m : ℂ)) * Complex.I)
def lens5DDonnellyEta (m : ℕ) (w : Fin 3 → ℤ) (q : ℤ) : ℝ :=
  -(1 / (4 * (m : ℝ))) * ∑ j ∈ Finset.Ico 1 m, Real.sin ((q : ℝ) * Real.pi * j / m) / ∏ i : Fin 3, Real.sin ((w i : ℝ) * Real.pi * j / m)
theorem lens5DHalfAngle_norm (m : ℕ) (a : ℤ) : ‖lens5DHalfAngle m a‖ = 1 := by
  simpa only [lens5DHalfAngle, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_natCast] using Complex.norm_exp_ofReal_mul_I ((a : ℝ) * Real.pi / (m : ℝ))
theorem lens5DHalfAngle_pow_m {m : ℕ} (hm : 0 < m) (a : ℤ) : lens5DHalfAngle m a ^ m = (-1 : ℂ) ^ a := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [lens5DHalfAngle, ← Complex.exp_nat_mul, show (m : ℂ) * ((a : ℂ) * Real.pi / (m : ℂ) * Complex.I) = (a : ℂ) * (Real.pi * Complex.I) by field_simp [hm0], Complex.exp_int_mul, Complex.exp_pi_mul_I]
theorem lens5DHalfAngle_pow_two_mul {m : ℕ} (hm : 0 < m) (a : ℤ) : lens5DHalfAngle m a ^ (2 * m) = 1 := by
  rw [mul_comm, pow_mul, lens5DHalfAngle_pow_m hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]; norm_num
theorem lens5DHalfAngle_spin_compat {m : ℕ} (hm : 0 < m) {w : Fin 3 → ℤ} {q : ℤ} (hpar : Even (w 0 + w 1 + w 2 + q)) :
    lens5DHalfAngle m q ^ m * ∏ i : Fin 3, lens5DHalfAngle m (w i) ^ m = 1 := by
  simp_rw [lens5DHalfAngle_pow_m hm, Fin.prod_univ_three]; have h1 : (-1 : ℂ) ≠ 0 := by norm_num
  rw [← zpow_add₀ h1, ← zpow_add₀ h1, ← zpow_add₀ h1]; rcases hpar with ⟨r, hr⟩; rw [show q + (w 0 + w 1 + w 2) = (2 : ℤ) * r by omega, zpow_mul]; norm_num
theorem lens5DHalfAngle_free {m : ℕ} (hm : 2 ≤ m) {w : Fin 3 → ℤ} (hcop : ∀ i : Fin 3, Int.gcd (w i) m = 1) :
    ∀ j ∈ Finset.Ico 1 m, ∀ i : Fin 3, ((lens5DHalfAngle m (w i)) ^ j) ^ 2 ≠ 1 := by
  intro j hj i hEq; have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [lens5DHalfAngle, ← pow_mul, ← Complex.exp_nat_mul] at hEq; obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hEq
  have hmul := congrArg (· * (m : ℂ)) hn; push_cast at hmul; field_simp [hm0] at hmul
  have hz : w i * (j : ℤ) = n * (m : ℤ) := by exact_mod_cast (show ((w i * (j : ℤ) : ℤ) : ℂ) = ((n * (m : ℤ) : ℤ) : ℂ) by push_cast; linear_combination hmul)
  have hdvd : m ∣ (w i).natAbs * j := ⟨n.natAbs, by have := congrArg Int.natAbs hz; rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this; rw [this, mul_comm]⟩
  have hle := Nat.le_of_dvd (by have := (Finset.mem_Ico.mp hj).1; omega) ((show Nat.Coprime m (w i).natAbs by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop i).dvd_of_dvd_mul_left hdvd)
  have := (Finset.mem_Ico.mp hj).2; omega
private lemma lens5DHalfAngle_inv_sub (m : ℕ) (a : ℤ) (j : ℕ) :
    ((lens5DHalfAngle m a) ^ j)⁻¹ - (lens5DHalfAngle m a) ^ j = -2 * Complex.I * (Real.sin ((a : ℝ) * Real.pi * j / m) : ℂ) := by
  set θ : ℝ := (a : ℝ) * Real.pi * j / m
  have hexp : (lens5DHalfAngle m a) ^ j = Complex.exp ((θ : ℂ) * Complex.I) := by rw [lens5DHalfAngle, ← Complex.exp_nat_mul]; congr 1; simp only [θ]; push_cast; ring
  rw [hexp, ← Complex.exp_neg, Complex.ofReal_sin, Complex.sin, show -((θ : ℂ) * Complex.I) = -(Complex.I * (θ : ℂ)) by ring, show -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) by ring, show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring]
  linear_combination (Complex.exp (-(Complex.I * (θ : ℂ))) - Complex.exp (Complex.I * (θ : ℂ))) * Complex.I_sq

/-- **Donnelly Trigonometric Abel Limit Theorem for Inhomogeneous 5D Lens Spaces.** -/
theorem weightedLens5D_trig_abel_limit {m : ℕ} (hm : 2 ≤ m) {w : Fin 3 → ℤ} {q : ℤ}
    (hcop : ∀ i : Fin 3, Int.gcd (w i) m = 1) (hpar : Even (w 0 + w 1 + w 2 + q)) :
    Tendsto (weightedLens5DAbelSeries (weighted_phase_ne_zero fun i => lens5DHalfAngle_norm m (w i)) (lens5DHalfAngle m q))
      (𝓝[<] (1 : ℝ)) (𝓝 ((lens5DDonnellyEta m w q : ℝ) : ℂ)) := by
  let ζ : Fin 3 → ℂ := fun i => lens5DHalfAngle m (w i); let u : ℂ := lens5DHalfAngle m q
  have hζnorm : ∀ i, ‖ζ i‖ = 1 := fun i => lens5DHalfAngle_norm m (w i)
  have hζ0 := weighted_phase_ne_zero hζnorm; have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have h2m : ∀ i, (ζ i) ^ (2 * m) = 1 := fun i => lens5DHalfAngle_pow_two_mul (by omega) (w i)
  have hspin : u ^ m * ∏ i : Fin 3, (ζ i) ^ m = 1 := lens5DHalfAngle_spin_compat (by omega) hpar
  have hfree := lens5DHalfAngle_free hm hcop; have hlim := weightedLens5D_abel_limit hm hζnorm h2m hspin hfree
  let T : ℕ → ℂ := fun j => -2 * u ^ j / ∏ i : Fin 3, (((ζ i) ^ j)⁻¹ - (ζ i) ^ j)
  have hpowsub : ∀ {x : ℂ}, x ≠ 0 → ∀ {j}, j ≤ m → x ^ (m - j) = x ^ m * (x ^ j)⁻¹ := fun {_} hx {_} hjm =>
    mul_right_cancel₀ (pow_ne_zero _ hx) <| by rw [← pow_add, Nat.sub_add_cancel hjm, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx), mul_one]
  have hrev : ∀ j ∈ Finset.Ico 1 m, T (m - j) = 2 * (u ^ j)⁻¹ / ∏ i : Fin 3, (((ζ i) ^ j)⁻¹ - (ζ i) ^ j) := fun j hj => by
    have hjm : j ≤ m := le_of_lt (Finset.mem_Ico.mp hj).2
    have hzinv : ∀ i, ((ζ i) ^ m)⁻¹ = (ζ i) ^ m := fun i => mul_left_cancel₀ (pow_ne_zero m (hζ0 i)) <| by
      rw [mul_inv_cancel₀ (pow_ne_zero m (hζ0 i)), ← sq, ← pow_mul, mul_comm, h2m i]
    have hden_rev : ∏ i : Fin 3, (((ζ i) ^ (m - j))⁻¹ - (ζ i) ^ (m - j)) = -(∏ i : Fin 3, (ζ i) ^ m) * ∏ i : Fin 3, (((ζ i) ^ j)⁻¹ - (ζ i) ^ j) := by
      simp_rw [show ∀ i : Fin 3, ((ζ i) ^ (m - j))⁻¹ - (ζ i) ^ (m - j) = -((ζ i) ^ m) * (((ζ i) ^ j)⁻¹ - (ζ i) ^ j)
        from fun i => by rw [hpowsub (hζ0 i) hjm, mul_inv, hzinv i, inv_inv]; ring, Finset.prod_mul_distrib, Fin.prod_univ_three]; ring
    have hPne : ∏ i : Fin 3, (((ζ i) ^ j)⁻¹ - (ζ i) ^ j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ h => hfree j hj i <| by
      have h2 := congrArg (· * (ζ i) ^ j) (sub_eq_zero.mp h); rw [inv_mul_cancel₀ (pow_ne_zero j (hζ0 i)), ← sq] at h2; exact h2.symm
    have hZne : ∏ i : Fin 3, (ζ i) ^ m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero m (hζ0 i)
    have hZsq : (∏ i : Fin 3, (ζ i) ^ m) ^ 2 = 1 := by rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun i _ => by rw [← pow_mul, mul_comm, h2m i]
    have hrel : u ^ m = ∏ i : Fin 3, (ζ i) ^ m := by have := congrArg (· * ∏ i : Fin 3, (ζ i) ^ m) hspin; rwa [mul_assoc, ← sq, hZsq, mul_one, one_mul] at this
    dsimp only [T]; rw [hpowsub hu0 hjm, hden_rev, hrel]; exact (div_eq_div_iff (mul_ne_zero (neg_ne_zero.mpr hZne) hPne) hPne).2 (by ring)
  have hsum_rev : ∑ j ∈ Finset.Ico 1 m, T j = ∑ j ∈ Finset.Ico 1 m, T (m - j) := Finset.sum_bij (fun j _ => m - j)
    (fun j hj => Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hj).2; omega, by have := (Finset.mem_Ico.mp hj).1; omega⟩)
    (fun _ h₁ _ h₂ heq => by have := (Finset.mem_Ico.mp h₁).2; have := (Finset.mem_Ico.mp h₂).2; omega)
    (fun k hk => ⟨m - k, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hk).2; omega, by have := (Finset.mem_Ico.mp hk).1; omega⟩, by have := (Finset.mem_Ico.mp hk).2; omega⟩)
    (fun j hj => by rw [Nat.sub_sub_self (le_of_lt (Finset.mem_Ico.mp hj).2)])
  have hval : (m : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 m, T j = ((lens5DDonnellyEta m w q : ℝ) : ℂ) := by
    rw [show ∑ j ∈ Finset.Ico 1 m, T j = (2 : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 m, (T j + T (m - j)) by rw [Finset.sum_add_distrib, ← hsum_rev]; ring]
    have hterm : ∀ j ∈ Finset.Ico 1 m, T j + T (m - j) = -(1 / 2 : ℂ) * ((Real.sin ((q : ℝ) * Real.pi * j / m) : ℂ) / ∏ i : Fin 3, (Real.sin ((w i : ℝ) * Real.pi * j / m) : ℂ)) := fun j hj => by
      rw [hrev j hj]; dsimp only [T]
      rw [← add_div, show -2 * u ^ j + 2 * (u ^ j)⁻¹ = 2 * ((u ^ j)⁻¹ - u ^ j) by ring, lens5DHalfAngle_inv_sub]
      dsimp only [ζ]; simp_rw [lens5DHalfAngle_inv_sub]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        show (-2 * Complex.I) ^ 3 = 8 * Complex.I by linear_combination -8 * Complex.I * Complex.I_sq,
        show 2 * (-2 * Complex.I * (Real.sin ((q : ℝ) * Real.pi * j / m) : ℂ)) = Complex.I * (-4 * (Real.sin ((q : ℝ) * Real.pi * j / m) : ℂ)) by ring,
        show 8 * Complex.I * ∏ i : Fin 3, (Real.sin ((w i : ℝ) * Real.pi * j / m) : ℂ) = Complex.I * (8 * ∏ i : Fin 3, (Real.sin ((w i : ℝ) * Real.pi * j / m) : ℂ)) by ring,
        mul_div_mul_left _ _ Complex.I_ne_zero]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; unfold lens5DDonnellyEta; push_cast; ring
  rwa [← hval]

/-! ### 4. Homogeneous Recovery & Inhomogeneous Separation Benchmarks -/

/-- Exact all-`m` closed form for `L₅(m; 1, 1, 1)` at `q = 1`: `-(m² - 1) / (12 m)`. -/
theorem lens5DDonnellyEta_homogeneous (m : ℕ) (hm : 2 ≤ m) :
    lens5DDonnellyEta m ![1, 1, 1] 1 = -((m : ℝ) ^ 2 - 1) / (12 * (m : ℝ)) := by
  unfold lens5DDonnellyEta
  rw [Finset.sum_congr rfl (g := fun j : ℕ => (1 : ℝ) / Real.sin (Real.pi * j / m) ^ 2) fun j hj => by
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjm⟩
    have hsin : Real.sin (Real.pi * j / m) ≠ 0 := ne_of_gt <| Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos, show (j : ℝ) < m by exact_mod_cast hjm]))
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_one, one_mul]; field_simp [hsin],
    LensSpace3DDiracEta.sum_inv_sin_sq_eq m hm]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hm0]; ring

/-- Specialization to `w = ![1, 1, 1]` recovers the homogeneous 5D Abel limit `-(m² - 1) / (12 m)`. -/
theorem lens5D_homogeneous_abel_limit (m : ℕ) (hm : 2 ≤ m) :
    Tendsto (homogeneousLensSpace5DAbelSeries (ζ := homogeneousLensSpace5DHalfAngle m)
        (Complex.exp_ne_zero _) (homogeneousLensSpace5DHalfAngle m))
      (𝓝[<] (1 : ℝ)) (𝓝 (((-((m : ℝ) ^ 2 - 1) / (12 * (m : ℝ)) : ℝ) : ℂ))) := by
  have hphase : lens5DHalfAngle m 1 = homogeneousLensSpace5DHalfAngle m := by unfold lens5DHalfAngle homogeneousLensSpace5DHalfAngle; simp
  have hlim := weightedLens5D_trig_abel_limit (m := m) (w := ![1, 1, 1]) (q := 1) hm (fun i => by fin_cases i <;> simp) ⟨2, by decide⟩
  rw [lens5DDonnellyEta_homogeneous m hm] at hlim
  have hconst : (fun i : Fin 3 => lens5DHalfAngle m ((![(1 : ℤ), 1, 1]) i)) = fun _ => homogeneousLensSpace5DHalfAngle m := by funext i; fin_cases i <;> exact hphase
  rwa [show weightedLens5DAbelSeries (weighted_phase_ne_zero fun i => lens5DHalfAngle_norm m ((![(1 : ℤ), 1, 1]) i)) (lens5DHalfAngle m 1) =
      homogeneousLensSpace5DAbelSeries (ζ := homogeneousLensSpace5DHalfAngle m) (Complex.exp_ne_zero _) (homogeneousLensSpace5DHalfAngle m) from
    funext fun t => by rw [← weightedLens5DAbelSeries_const (ζ₀ := homogeneousLensSpace5DHalfAngle m) (Complex.exp_ne_zero _)]; simp only [hconst, hphase]] at hlim

/-- Small-order homogeneous evaluations (`ℝℙ⁵ = -1/8`, `L₅(3) = -2/9`, `L₅(4) = -5/16`, `L₅(5) = -2/5`). -/
theorem lens5D_homogeneous_small_values :
    lens5DDonnellyEta 2 ![1, 1, 1] 1 = -(1 / 8 : ℝ) ∧ lens5DDonnellyEta 3 ![1, 1, 1] 1 = -(2 / 9 : ℝ) ∧
    lens5DDonnellyEta 4 ![1, 1, 1] 1 = -(5 / 16 : ℝ) ∧ lens5DDonnellyEta 5 ![1, 1, 1] 1 = -(2 / 5 : ℝ) := by
  simp only [lens5DDonnellyEta_homogeneous 2 (by omega), lens5DDonnellyEta_homogeneous 3 (by omega),
    lens5DDonnellyEta_homogeneous 4 (by omega), lens5DDonnellyEta_homogeneous 5 (by omega)]; norm_num

/-- Exact evaluations on `L₅(4; 1, 1, 3)` (`-3/16`) and orientation-reversed `L₅(4; 1, 1, -1)` (`+5/16`). -/
theorem lens5DDonnellyEta_l54_113 : lens5DDonnellyEta 4 ![1, 1, 3] 1 = -(3 / 16 : ℝ) := by
  unfold lens5DDonnellyEta
  rw [show Finset.Ico 1 4 = {1, 2, 3} by decide, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_one, Int.cast_ofNat, Nat.cast_one, Nat.cast_ofNat, one_mul, mul_one]
  have hs1 := Real.sin_pi_div_four
  have hs3 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, hs1]
  have hs2 : Real.sin (Real.pi * 2 / 4) = 1 := by rw [show Real.pi * 2 / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hs6 : Real.sin (3 * Real.pi * 2 / 4) = -1 := by rw [show 3 * Real.pi * 2 / 4 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hs9 : Real.sin (3 * Real.pi * 3 / 4) = Real.sqrt 2 / 2 := by rw [show 3 * Real.pi * 3 / 4 = Real.pi / 4 + 2 * Real.pi by ring, Real.sin_add_two_pi, hs1]
  have h1 : Real.sin (Real.pi * 3 / 4) = Real.sqrt 2 / 2 := by rw [show Real.pi * 3 / 4 = 3 * Real.pi / 4 by ring, hs3]
  rw [hs1, hs3, hs2, hs6, hs9, h1]; field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem lens5DDonnellyEta_l54_11neg1 : lens5DDonnellyEta 4 ![1, 1, -1] 1 = (5 / 16 : ℝ) := by
  have hneg : lens5DDonnellyEta 4 ![1, 1, -1] 1 = -lens5DDonnellyEta 4 ![1, 1, 1] 1 := by
    unfold lens5DDonnellyEta; rw [← mul_neg, ← Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_congr rfl fun j _ => by
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_div, Real.sin_neg]; ring
  rw [hneg, lens5D_homogeneous_small_values.2.2.1]; norm_num

/-- First-principles Abel limit for `L₅(4; 1, 1, 3)` at `q = 1` (`-3/16`) and separation from `L₅(4; 1, 1, 1)`. -/
theorem l54_113_abel_limit :
    Tendsto (weightedLens5DAbelSeries (weighted_phase_ne_zero fun i => lens5DHalfAngle_norm 4 ((![(1 : ℤ), 1, 3]) i)) (lens5DHalfAngle 4 1))
      (𝓝[<] (1 : ℝ)) (𝓝 (-(3 / 16 : ℂ))) := by
  simpa [lens5DDonnellyEta_l54_113] using
    weightedLens5D_trig_abel_limit (m := 4) (w := ![1, 1, 3]) (q := 1) (by omega) (fun i => by fin_cases i <;> decide) ⟨3, by decide⟩

theorem lens5D_l54_separation : lens5DDonnellyEta 4 ![1, 1, 1] 1 ≠ lens5DDonnellyEta 4 ![1, 1, 3] 1 := by
  rw [lens5D_homogeneous_small_values.2.2.1, lens5DDonnellyEta_l54_113]; norm_num

/-- Exact evaluations on `L₅(5; 1, 1, 2)` (`q = 2, 4`) and `L₅(5; 1, 1, 1)` (`q = 7, 9`). -/
theorem lens5DDonnellyEta_l55_benchmarks :
    lens5DDonnellyEta 5 ![1, 1, 2] 2 = -(2 / 5 : ℝ) ∧ lens5DDonnellyEta 5 ![1, 1, 2] 4 = 0 ∧
    lens5DDonnellyEta 5 ![1, 1, 1] 7 = (2 / 5 : ℝ) ∧ lens5DDonnellyEta 5 ![1, 1, 1] 9 = (2 / 5 : ℝ) := by
  have hsum5 : ∑ j ∈ Finset.Ico (1 : ℕ) 5, (1 : ℝ) / Real.sin (Real.pi * j / 5) ^ 2 = 8 := by
    have h := LensSpace3DDiracEta.sum_inv_sin_sq_eq 5 (by omega); norm_num at h; simpa [one_div] using h
  have hsin1 : ∀ j ∈ Finset.Ico (1 : ℕ) 5, Real.sin (Real.pi * j / 5) ≠ 0 := fun j hj => by
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hj5⟩
    exact ne_of_gt <| Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos, show (j : ℝ) < 5 by exact_mod_cast hj5]))
  have hsin2 : ∀ j ∈ Finset.Ico (1 : ℕ) 5, Real.sin (2 * Real.pi * j / 5) ≠ 0 := fun j hj => by
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hj5⟩; have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact ne_of_gt <| Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    · exact ne_of_gt <| Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    · rw [show 2 * Real.pi * ((3 : ℕ) : ℝ) / 5 = Real.pi / 5 + Real.pi by push_cast; ring, Real.sin_add_pi]
      exact neg_ne_zero.mpr <| ne_of_gt <| Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    · rw [show 2 * Real.pi * ((4 : ℕ) : ℝ) / 5 = 3 * Real.pi / 5 + Real.pi by push_cast; ring, Real.sin_add_pi]
      exact neg_ne_zero.mpr <| ne_of_gt <| Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lens5DDonnellyEta
    rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, Finset.sum_congr rfl (g := fun j : ℕ => (1 : ℝ) / Real.sin (Real.pi * j / 5) ^ 2) fun j hj => by
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_one, Int.cast_ofNat, one_mul]
      field_simp [hsin2 j hj, hsin1 j hj], hsum5]; norm_num
  · unfold lens5DDonnellyEta
    rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, Finset.sum_congr rfl (g := fun j : ℕ => 2 * ((1 : ℝ) / Real.sin (Real.pi * j / 5) ^ 2) - 4) fun j hj => by
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_one, Int.cast_ofNat, one_mul]
      have h4 : Real.sin (4 * Real.pi * j / 5) = 2 * Real.sin (2 * Real.pi * j / 5) * (1 - 2 * Real.sin (Real.pi * j / 5) ^ 2) := by
        rw [show (4 : ℝ) * Real.pi * j / 5 = 2 * (2 * Real.pi * j / 5) by ring, Real.sin_two_mul,
          show (2 : ℝ) * Real.pi * j / 5 = 2 * (Real.pi * j / 5) by ring, Real.cos_two_mul']
        linear_combination 2 * Real.sin (2 * (Real.pi * j / 5)) * Real.sin_sq_add_cos_sq (Real.pi * j / 5)
      rw [h4]; field_simp [hsin2 j hj, hsin1 j hj]; ring, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum5, Finset.sum_const, Nat.card_Ico]; norm_num
  · unfold lens5DDonnellyEta
    rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, Finset.sum_congr rfl (g := fun j : ℕ => 4 - 3 * ((1 : ℝ) / Real.sin (Real.pi * j / 5) ^ 2)) fun j hj => by
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_one, Int.cast_ofNat, one_mul]
      rw [show (7 : ℝ) * Real.pi * j / 5 = -(3 * (Real.pi * j / 5)) + (j : ℕ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_three_mul]; field_simp [hsin1 j hj]; ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hsum5, Finset.sum_const, Nat.card_Ico]; norm_num
  · unfold lens5DDonnellyEta
    rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, Finset.sum_congr rfl (g := fun j : ℕ => -((1 : ℝ) / Real.sin (Real.pi * j / 5) ^ 2)) fun j hj => by
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_one, Int.cast_ofNat, one_mul]
      rw [show (9 : ℝ) * Real.pi * j / 5 = -(Real.pi * j / 5) + (j : ℕ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_neg]; field_simp [hsin1 j hj], Finset.sum_neg_distrib, hsum5]; norm_num

/-- First-principles Abel limits for `L₅(5; 1, 1, 2)` at `q = 2` (`-2/5`) and `q = 4` (`0`). -/
theorem l55_112_abel_limits :
    Tendsto (weightedLens5DAbelSeries (weighted_phase_ne_zero fun i => lens5DHalfAngle_norm 5 ((![(1 : ℤ), 1, 2]) i)) (lens5DHalfAngle 5 2))
      (𝓝[<] (1 : ℝ)) (𝓝 (-(2 / 5 : ℂ))) ∧
    Tendsto (weightedLens5DAbelSeries (weighted_phase_ne_zero fun i => lens5DHalfAngle_norm 5 ((![(1 : ℤ), 1, 2]) i)) (lens5DHalfAngle 5 4))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hcop : ∀ i : Fin 3, Int.gcd ((![(1 : ℤ), 1, 2]) i) 5 = 1 := fun i => by fin_cases i <;> decide
  exact ⟨by simpa [lens5DDonnellyEta_l55_benchmarks.1] using weightedLens5D_trig_abel_limit (m := 5) (q := 2) (by omega) hcop ⟨3, by decide⟩,
    by simpa [lens5DDonnellyEta_l55_benchmarks.2.1] using weightedLens5D_trig_abel_limit (m := 5) (q := 4) (by omega) hcop ⟨4, by decide⟩⟩

/-- Twisted `η`-invariants `(ρ₁, ρ₂)` prove `L₅(5; 1, 1, 2)` is not a `ℤ`-multiple of `L₅(5; 1, 1, 1)` modulo `ℤ`. -/
theorem lens5D_l55_torsion_independence :
    ¬ ∃ (c k₁ k₂ : ℤ),
      (c : ℝ) * lens5DDonnellyEta 5 ![1, 1, 1] 7 - lens5DDonnellyEta 5 ![1, 1, 2] 2 = (k₁ : ℝ) ∧
      (c : ℝ) * lens5DDonnellyEta 5 ![1, 1, 1] 9 - lens5DDonnellyEta 5 ![1, 1, 2] 4 = (k₂ : ℝ) := by
  rintro ⟨c, k₁, k₂, h1, h2⟩
  rw [lens5DDonnellyEta_l55_benchmarks.1, lens5DDonnellyEta_l55_benchmarks.2.2.1] at h1
  rw [lens5DDonnellyEta_l55_benchmarks.2.1, lens5DDonnellyEta_l55_benchmarks.2.2.2] at h2
  have h5 : (2 : ℤ) = 5 * (k₁ - k₂) := by exact_mod_cast (show (2 : ℝ) = ((5 * (k₁ - k₂) : ℤ) : ℝ) by push_cast; linarith)
  omega

/-- Master theorem bundling weighted Dirac equivariance, Abel limit, Donnelly trigonometric
formula, all-`m` homogeneous recovery, and inhomogeneous separation benchmarks. -/
theorem inhomogeneousLensSpace5D_master :
    (∀ s (ζ : Fin 3 → ℂ), (∀ i, ζ i ≠ 0) → ∀ u k,
      (diracChiral s k).comp (weightedActionChiral s ζ u (k + 1)) = (weightedActionChiral (!s) ζ u k).comp (diracChiral s k)) ∧
    (∀ {m : ℕ}, 2 ≤ m → ∀ {w : Fin 3 → ℤ} {q : ℤ}, (∀ i, Int.gcd (w i) m = 1) → Even (w 0 + w 1 + w 2 + q) →
      Tendsto (weightedLens5DAbelSeries (weighted_phase_ne_zero fun i => lens5DHalfAngle_norm m (w i)) (lens5DHalfAngle m q))
        (𝓝[<] (1 : ℝ)) (𝓝 ((lens5DDonnellyEta m w q : ℝ) : ℂ))) ∧
    (∀ m : ℕ, 2 ≤ m → lens5DDonnellyEta m ![1, 1, 1] 1 = -((m : ℝ) ^ 2 - 1) / (12 * (m : ℝ))) ∧
    (lens5DDonnellyEta 4 ![1, 1, 1] 1 = -(5 / 16 : ℝ) ∧ lens5DDonnellyEta 4 ![1, 1, 3] 1 = -(3 / 16 : ℝ) ∧
      lens5DDonnellyEta 4 ![1, 1, 1] 1 ≠ lens5DDonnellyEta 4 ![1, 1, 3] 1) ∧
    (lens5DDonnellyEta 5 ![1, 1, 2] 2 = -(2 / 5 : ℝ) ∧ lens5DDonnellyEta 5 ![1, 1, 2] 4 = 0 ∧
      ¬ ∃ (c k₁ k₂ : ℤ),
        (c : ℝ) * lens5DDonnellyEta 5 ![1, 1, 1] 7 - lens5DDonnellyEta 5 ![1, 1, 2] 2 = (k₁ : ℝ) ∧
        (c : ℝ) * lens5DDonnellyEta 5 ![1, 1, 1] 9 - lens5DDonnellyEta 5 ![1, 1, 2] 4 = (k₂ : ℝ)) :=
  ⟨fun s _ hζ u k => diracChiral_weighted_equivariant s hζ u k,
   fun {_} hm {_ _} hcop hpar => weightedLens5D_trig_abel_limit hm hcop hpar,
   lens5DDonnellyEta_homogeneous,
   ⟨lens5D_homogeneous_small_values.2.2.1, lens5DDonnellyEta_l54_113, lens5D_l54_separation⟩,
   ⟨lens5DDonnellyEta_l55_benchmarks.1, lens5DDonnellyEta_l55_benchmarks.2.1, lens5D_l55_torsion_independence⟩⟩

end
end EverythingIsALie.Topology.InhomogeneousLensSpace5D
