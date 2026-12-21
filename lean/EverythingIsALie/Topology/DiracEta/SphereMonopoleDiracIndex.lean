/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.General.GroupCharacters

/-!
# 2D Sphere `S² = SU(2)/U(1)` Monopole Dirac Spectrum and Atiyah–Singer Index Theorem

Constructs the `U(1)`-isotropy weight subspaces `s2WeightSpace n q ⊆ SU2SpinSpace n`, proves
exact Frobenius reciprocity multiplicity `dim = 1` iff `|q| ≤ n ∧ 2 ∣ (n - q)`, constructs the
explicit `SU(2)`-equivariant chiral Dirac operators `diracS2Plus k n` and `diracS2Minus k n`
induced by the `sl₂(ℂ)` root-vector ladder operators `E₊, E₋`, proves the exact 2D
Parthasarathy/Lichnerowicz formula `D_k² = ((n + 1)² - k²) / 4 · id`, computes exact kernel
dimensions for every monopole charge `k ∈ ℤ`, and proves both the 2D Atiyah–Singer index theorem
`ind(D_k) = k` and exact McKean–Singer heat-kernel supertrace cancellation at every cutoff
`N + 1 ≥ |k|`.
-/

namespace EverythingIsALie.Topology.HomogeneousDiracIndex
open EverythingIsALie.CompactLie

open scoped Matrix BigOperators
open EverythingIsALie.Lie

noncomputable section

/-! ### 1. `U(1)` Weight Spaces in `SU2SpinSpace n` and Frobenius Reciprocity -/

private lemma exp_int_mul_I_eq_one_iff (m : ℤ) :
    (∀ θ : ℝ, Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) = 1) ↔ m = 0 := by
  constructor
  · intro h
    by_contra hm
    have hpi := h (Real.pi / (2 * (m : ℝ)))
    have harg : (m : ℂ) * (((Real.pi / (2 * (m : ℝ)) : ℝ) : ℂ)) * Complex.I =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [Int.cast_ne_zero.mpr hm]
    rw [harg, Complex.exp_mul_I] at hpi
    have him := congrArg Complex.im hpi
    simp at him
  · rintro rfl θ; simp

/-- The `U(1)`-isotropy weight subspace of charge `q : ℤ` inside the spin-`n/2` `SU(2)` module. -/
def s2WeightSpace (n : ℕ) (q : ℤ) : Submodule ℂ (SU2SpinSpace n) where
  carrier := {v | ∀ θ : ℝ, su2SpinGroupRep n (su2Torus θ) v =
    Complex.exp ((q : ℂ) * (θ : ℂ) * Complex.I) • v}
  add_mem' hx hy θ := by rw [map_add, hx θ, hy θ, smul_add]
  zero_mem' θ := by rw [map_zero, smul_zero]
  smul_mem' c _ hx θ := by rw [map_smul, hx θ, smul_comm]

/-- Weight-selection predicate for `U(1)` charge `q` inside `SU2SpinSpace n`: `|q| ≤ n` and `2 ∣ (n - q)`. -/
def s2HasWeight (n : ℕ) (q : ℤ) : Prop := |q| ≤ (n : ℤ) ∧ (2 : ℤ) ∣ ((n : ℤ) - q)

instance (n : ℕ) (q : ℤ) : Decidable (s2HasWeight n q) := by unfold s2HasWeight; infer_instance

private lemma su2SpinBasis_repr_torus (n : ℕ) (θ : ℝ) (v : SU2SpinSpace n) (r : Fin (n + 1)) :
    (su2SpinBasis n).repr (su2SpinGroupRep n (su2Torus θ) v) r =
      Complex.exp (((n : ℤ) - 2 * (r : ℤ)) * (θ : ℂ) * Complex.I) * (su2SpinBasis n).repr v r := by
  conv_lhs => rw [← (su2SpinBasis n).sum_repr v]
  simp only [map_sum, map_smul, su2SpinGroupRep_torus_diag, Finsupp.coe_finsetSum,
    Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, Module.Basis.repr_self, smul_eq_mul]
  rw [Finset.sum_eq_single r (fun k _ hkr => by simp [Finsupp.single_eq_of_ne (Ne.symm hkr)])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [mul_comm]

lemma mem_s2WeightSpace_iff (n : ℕ) (q : ℤ) (v : SU2SpinSpace n) :
    v ∈ s2WeightSpace n q ↔
      ∀ r : Fin (n + 1), (n : ℤ) - 2 * (r : ℤ) ≠ q → (su2SpinBasis n).repr v r = 0 := by
  constructor
  · intro hv r hne
    by_contra hvr
    have hall : ∀ θ : ℝ, Complex.exp ((((n : ℤ) - 2 * (r : ℤ) - q : ℤ) : ℂ) * (θ : ℂ) * Complex.I) = 1 := by
      intro θ
      have hrep := congrArg (fun w => (su2SpinBasis n).repr w r) (hv θ)
      rw [su2SpinBasis_repr_torus, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hrep
      have hexp := mul_right_cancel₀ hvr hrep
      rw [show ((((n : ℤ) - 2 * (r : ℤ) - q : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
          (((n : ℤ) - 2 * (r : ℤ)) * (θ : ℂ) * Complex.I) - ((q : ℂ) * (θ : ℂ) * Complex.I) by
            push_cast; ring, Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]
    have h0 := (exp_int_mul_I_eq_one_iff _).mp hall
    omega
  · intro h θ
    apply (su2SpinBasis n).repr.injective
    ext r
    rw [su2SpinBasis_repr_torus, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases heq : (n : ℤ) - 2 * (r : ℤ) = q
    · rw [← heq]; push_cast; rfl
    · rw [h r heq, mul_zero, mul_zero]

/-- Explicit 1D linear equivalence `s2WeightSpace n q ≃ₗ[ℂ] ℂ` whenever `s2HasWeight n q`. -/
def s2WeightSpaceEquiv (n : ℕ) (q : ℤ) (hw : s2HasWeight n q) : s2WeightSpace n q ≃ₗ[ℂ] ℂ :=
  let r₀ : Fin (n + 1) := ⟨(((n : ℤ) - q) / 2).toNat, by
    obtain ⟨habs, t, ht⟩ := hw; have := abs_le.mp habs; omega⟩
  have hr₀ : (n : ℤ) - 2 * (r₀ : ℤ) = q := by
    obtain ⟨habs, t, ht⟩ := hw; have := abs_le.mp habs
    have hval : (r₀ : ℤ) = t := by simp [r₀, ht]; omega
    omega
  have hmem : su2SpinBasis n r₀ ∈ s2WeightSpace n q :=
    (mem_s2WeightSpace_iff n q _).mpr fun r hne => by
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne]
      intro h; subst h; exact hne hr₀
  { toFun := fun v => (su2SpinBasis n).repr v.1 r₀
    invFun := fun c => c • ⟨su2SpinBasis n r₀, hmem⟩
    map_add' := fun _ _ => by simp
    map_smul' := fun _ _ => by simp
    left_inv := fun v => Subtype.ext <| (su2SpinBasis n).repr.injective <| by
      ext r
      simp only [SetLike.val_smul, map_smul, Module.Basis.repr_self, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      by_cases hr : r = r₀
      · subst hr; simp
      · have hneq : (n : ℤ) - 2 * (r : ℤ) ≠ q := fun heq => hr (Fin.ext (by omega))
        rw [Finsupp.single_eq_of_ne hr, mul_zero, ((mem_s2WeightSpace_iff n q v.1).mp v.2) r hneq]
    right_inv := fun c => by simp }

lemma s2WeightSpace_subsingleton_of_not (n : ℕ) (q : ℤ) (hw : ¬ s2HasWeight n q) :
    Subsingleton (s2WeightSpace n q) :=
  ⟨fun u v => Subtype.ext <| (su2SpinBasis n).repr.injective <| by
    ext r
    have hz : ∀ w : s2WeightSpace n q, (su2SpinBasis n).repr w.1 r = 0 := fun w =>
      (mem_s2WeightSpace_iff n q w.1).mp w.2 r fun heq => hw ⟨by
        have hr1 : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r.1
        have hr2 : (r : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr (Nat.lt_succ_iff.mp r.2)
        rw [abs_le]; omega, ⟨(r : ℤ), by omega⟩⟩
    rw [hz u, hz v]⟩

/-- Exact Frobenius reciprocity multiplicity on `S² = SU(2)/U(1)`:
`dim Hom_{U(1)}(ℂ_q, V_{n/2}) = 1` if `|q| ≤ n` and `2 ∣ (n - q)`, and `0` otherwise. -/
theorem finrank_s2WeightSpace (n : ℕ) (q : ℤ) :
    Module.finrank ℂ (s2WeightSpace n q) = if s2HasWeight n q then 1 else 0 := by
  by_cases hw : s2HasWeight n q
  · rw [if_pos hw, (s2WeightSpaceEquiv n q hw).finrank_eq, Module.finrank_self]
  · rw [if_neg hw]
    have : Subsingleton (s2WeightSpace n q) := s2WeightSpace_subsingleton_of_not n q hw
    exact Module.finrank_zero_of_subsingleton

/-! ### 2. `sl₂(ℂ)` Ladder Operators, Chiral Dirac Operator, and 2D Parthasarathy Formula -/

/-- The `sl₂(ℂ)` raising (`E₊`) and lowering (`E₋`) ladder operators on `SU2SpinSpace n`. -/
def su2LadderPlus (n : ℕ) : Module.End ℂ (SU2SpinSpace n) :=
  (su2SpinBasis n).constr ℂ fun r =>
    if h : 0 < r.1 then (r.1 : ℂ) • su2SpinBasis n ⟨r.1 - 1, by omega⟩ else 0

def su2LadderMinus (n : ℕ) : Module.End ℂ (SU2SpinSpace n) :=
  (su2SpinBasis n).constr ℂ fun r =>
    if h : r.1 < n then ((n - r.1 : ℕ) : ℂ) • su2SpinBasis n ⟨r.1 + 1, by omega⟩ else 0

private lemma su2LadderPlus_basis (n : ℕ) (r : Fin (n + 1)) :
    su2LadderPlus n (su2SpinBasis n r) =
      if h : 0 < r.1 then (r.1 : ℂ) • su2SpinBasis n ⟨r.1 - 1, by omega⟩ else 0 :=
  Module.Basis.constr_basis (su2SpinBasis n) ℂ _ r

private lemma su2LadderMinus_basis (n : ℕ) (r : Fin (n + 1)) :
    su2LadderMinus n (su2SpinBasis n r) =
      if h : r.1 < n then ((n - r.1 : ℕ) : ℂ) • su2SpinBasis n ⟨r.1 + 1, by omega⟩ else 0 :=
  Module.Basis.constr_basis (su2SpinBasis n) ℂ _ r

private lemma su2LadderPlus_mem_weight (n : ℕ) (q : ℤ) {v : SU2SpinSpace n}
    (hv : v ∈ s2WeightSpace n q) : su2LadderPlus n v ∈ s2WeightSpace n (q + 2) := by
  rw [← (su2SpinBasis n).sum_repr v, map_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [map_smul]
  by_cases heq : (n : ℤ) - 2 * (r : ℤ) = q
  · refine Submodule.smul_mem _ _ ?_
    rw [su2LadderPlus_basis]; split_ifs with hr
    · refine Submodule.smul_mem _ _ ((mem_s2WeightSpace_iff n (q + 2) _).mpr fun s hne => ?_)
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne]
      intro hs; subst hs; apply hne; dsimp; omega
    · exact Submodule.zero_mem _
  · rw [(mem_s2WeightSpace_iff n q v).mp hv r heq, zero_smul]; exact Submodule.zero_mem _

private lemma su2LadderMinus_mem_weight (n : ℕ) (q : ℤ) {v : SU2SpinSpace n}
    (hv : v ∈ s2WeightSpace n q) : su2LadderMinus n v ∈ s2WeightSpace n (q - 2) := by
  rw [← (su2SpinBasis n).sum_repr v, map_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [map_smul]
  by_cases heq : (n : ℤ) - 2 * (r : ℤ) = q
  · refine Submodule.smul_mem _ _ ?_
    rw [su2LadderMinus_basis]; split_ifs with hr
    · refine Submodule.smul_mem _ _ ((mem_s2WeightSpace_iff n (q - 2) _).mpr fun s hne => ?_)
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne]
      intro hs; subst hs; apply hne; dsimp; omega
    · exact Submodule.zero_mem _
  · rw [(mem_s2WeightSpace_iff n q v).mp hv r heq, zero_smul]; exact Submodule.zero_mem _

/-- Exact Parthasarathy/Lichnerowicz eigenvalue squared `λ²_{n,k} = ((n + 1)² - k²) / 4` on `S²`. -/
def s2DiracEigSq (k : ℤ) (n : ℕ) : ℂ := (((n : ℂ) + 1) ^ 2 - (k : ℂ) ^ 2) / 4

private lemma su2LadderMinus_comp_plus_weight (k : ℤ) (n : ℕ) {v : SU2SpinSpace n}
    (hv : v ∈ s2WeightSpace n (k - 1)) :
    su2LadderMinus n (su2LadderPlus n v) = s2DiracEigSq k n • v := by
  conv_lhs => rw [← (su2SpinBasis n).sum_repr v]
  conv_rhs => rw [← (su2SpinBasis n).sum_repr v]
  rw [map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases heq : (n : ℤ) - 2 * (r : ℤ) = k - 1
  · rw [map_smul, map_smul, smul_comm, su2LadderPlus_basis]
    split_ifs with hr
    · rw [map_smul, su2LadderMinus_basis, dif_pos (by omega : r.1 - 1 < n), smul_smul, smul_smul, smul_smul]
      have hidx : (⟨r.1 - 1 + 1, by omega⟩ : Fin (n + 1)) = r := Fin.ext (by dsimp; omega)
      rw [hidx]; congr 1
      have hkC : (k : ℂ) = (n : ℂ) + 1 - 2 * (r.1 : ℂ) := by
        exact_mod_cast (by omega : k = (n : ℤ) + 1 - 2 * (r.1 : ℤ))
      have hsub : ((n - (r.1 - 1) : ℕ) : ℂ) = (n : ℂ) - (r.1 : ℂ) + 1 := by
        rw [Nat.cast_sub (by omega : r.1 - 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ r.1)]; push_cast; ring
      rw [s2DiracEigSq, hkC, hsub]; ring
    · have hkC : (k : ℂ) = (n : ℂ) + 1 := by exact_mod_cast (by omega : k = (n : ℤ) + 1)
      rw [map_zero, smul_zero, s2DiracEigSq, hkC, sub_self, zero_div, zero_smul, smul_zero]
  · rw [(mem_s2WeightSpace_iff n (k - 1) v).mp hv r heq, zero_smul, map_zero, map_zero, smul_zero]

private lemma su2LadderPlus_comp_minus_weight (k : ℤ) (n : ℕ) {v : SU2SpinSpace n}
    (hv : v ∈ s2WeightSpace n (k + 1)) :
    su2LadderPlus n (su2LadderMinus n v) = s2DiracEigSq k n • v := by
  conv_lhs => rw [← (su2SpinBasis n).sum_repr v]
  conv_rhs => rw [← (su2SpinBasis n).sum_repr v]
  rw [map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases heq : (n : ℤ) - 2 * (r : ℤ) = k + 1
  · rw [map_smul, map_smul, smul_comm, su2LadderMinus_basis]
    split_ifs with hr
    · rw [map_smul, su2LadderPlus_basis, dif_pos (by omega : 0 < r.1 + 1), smul_smul, smul_smul, smul_smul]
      have hidx : (⟨r.1 + 1 - 1, by omega⟩ : Fin (n + 1)) = r := Fin.ext rfl
      rw [hidx]; congr 1
      have hkC : (k : ℂ) = (n : ℂ) - 1 - 2 * (r.1 : ℂ) := by
        exact_mod_cast (by omega : k = (n : ℤ) - 1 - 2 * (r.1 : ℤ))
      have hsub : ((n - r.1 : ℕ) : ℂ) = (n : ℂ) - (r.1 : ℂ) := by rw [Nat.cast_sub (by omega : r.1 ≤ n)]
      rw [s2DiracEigSq, hkC, hsub]; push_cast; ring
    · have hkC : (k : ℂ) = -((n : ℂ) + 1) := by exact_mod_cast (by omega : k = -((n : ℤ) + 1))
      rw [map_zero, smul_zero, s2DiracEigSq, hkC]; ring_nf; simp
  · rw [(mem_s2WeightSpace_iff n (k + 1) v).mp hv r heq, zero_smul, map_zero, map_zero, smul_zero]

/-- Spin-`n/2` positive- and negative-chirality harmonic spinor sectors on `S²` twisted by `O(k)`,
realized via Frobenius reciprocity `Hom_ℂ(W_{k ∓ 1}(n), V_{n/2})`. -/
abbrev S2PosSector (k : ℤ) (n : ℕ) : Type _ := s2WeightSpace n (k - 1) →ₗ[ℂ] SU2SpinSpace n
abbrev S2NegSector (k : ℤ) (n : ℕ) : Type _ := s2WeightSpace n (k + 1) →ₗ[ℂ] SU2SpinSpace n

/-- Restriction of `E₊ : W_{k-1}(n) → W_{k+1}(n)` and `E₋ : W_{k+1}(n) → W_{k-1}(n)`. -/
def s2WeightRaise (k : ℤ) (n : ℕ) : s2WeightSpace n (k - 1) →ₗ[ℂ] s2WeightSpace n (k + 1) :=
  ⟨⟨fun v => ⟨su2LadderPlus n v.1, by have h := su2LadderPlus_mem_weight n (k - 1) v.2; rwa [show k - 1 + 2 = k + 1 by ring] at h⟩,
    fun _ _ => Subtype.ext (map_add _ _ _)⟩, fun _ _ => Subtype.ext (map_smul _ _ _)⟩

def s2WeightLower (k : ℤ) (n : ℕ) : s2WeightSpace n (k + 1) →ₗ[ℂ] s2WeightSpace n (k - 1) :=
  ⟨⟨fun v => ⟨su2LadderMinus n v.1, by have h := su2LadderMinus_mem_weight n (k + 1) v.2; rwa [show k + 1 - 2 = k - 1 by ring] at h⟩,
    fun _ _ => Subtype.ext (map_add _ _ _)⟩, fun _ _ => Subtype.ext (map_smul _ _ _)⟩

/-- Explicit `SU(2)`-equivariant chiral Dirac operators `D_k⁺`, `D_k⁻`, and full `D_k = [[0, D_k⁻], [D_k⁺, 0]]`. -/
def diracS2Plus (k : ℤ) (n : ℕ) : S2PosSector k n →ₗ[ℂ] S2NegSector k n :=
  ⟨⟨fun f => f.comp (s2WeightLower k n), fun _ _ => LinearMap.ext fun _ => rfl⟩, fun _ _ => LinearMap.ext fun _ => rfl⟩

def diracS2Minus (k : ℤ) (n : ℕ) : S2NegSector k n →ₗ[ℂ] S2PosSector k n :=
  ⟨⟨fun g => g.comp (s2WeightRaise k n), fun _ _ => LinearMap.ext fun _ => rfl⟩, fun _ _ => LinearMap.ext fun _ => rfl⟩

def diracS2Full (k : ℤ) (n : ℕ) : Module.End ℂ (S2PosSector k n × S2NegSector k n) :=
  ⟨⟨fun p => (diracS2Minus k n p.2, diracS2Plus k n p.1), fun _ _ => by simp [Prod.mk_add_mk]⟩,
   fun _ _ => by simp [Prod.smul_mk]⟩

/-- Compact `SU(2)` left-translation representation on `S2PosSector k n` and `S2NegSector k n`. -/
def s2PosAction (k : ℤ) (n : ℕ) (U : CompactSU 2) : Module.End ℂ (S2PosSector k n) :=
  ⟨⟨fun f => (su2SpinGroupRep n U).comp f, fun _ _ => LinearMap.ext fun _ => by simp⟩,
   fun _ _ => LinearMap.ext fun _ => by simp⟩

def s2NegAction (k : ℤ) (n : ℕ) (U : CompactSU 2) : Module.End ℂ (S2NegSector k n) :=
  ⟨⟨fun g => (su2SpinGroupRep n U).comp g, fun _ _ => LinearMap.ext fun _ => by simp⟩,
   fun _ _ => LinearMap.ext fun _ => by simp⟩

/-- Exact `SU(2)`-equivariance of `diracS2Plus k n` and `diracS2Minus k n`. -/
theorem diracS2_equivariant (k : ℤ) (n : ℕ) (U : CompactSU 2) :
    diracS2Plus k n ∘ₗ s2PosAction k n U = s2NegAction k n U ∘ₗ diracS2Plus k n ∧
    diracS2Minus k n ∘ₗ s2NegAction k n U = s2PosAction k n U ∘ₗ diracS2Minus k n :=
  ⟨LinearMap.ext fun _ => LinearMap.ext fun _ => rfl,
   LinearMap.ext fun _ => LinearMap.ext fun _ => rfl⟩

/-- **Exact 2D Parthasarathy / Lichnerowicz Formula on `S²`:**
`D_k⁻ ∘ D_k⁺ = ((n + 1)² - k²)/4 · id`, `D_k⁺ ∘ D_k⁻ = ((n + 1)² - k²)/4 · id`, and
`D_k² = ((n + 1)² - k²)/4 · id`. -/
theorem diracS2_parthasarathy (k : ℤ) (n : ℕ) :
    diracS2Minus k n ∘ₗ diracS2Plus k n = s2DiracEigSq k n • LinearMap.id ∧
    diracS2Plus k n ∘ₗ diracS2Minus k n = s2DiracEigSq k n • LinearMap.id ∧
    diracS2Full k n * diracS2Full k n = s2DiracEigSq k n • LinearMap.id := by
  have hmp : diracS2Minus k n ∘ₗ diracS2Plus k n = s2DiracEigSq k n • LinearMap.id :=
    LinearMap.ext fun f => LinearMap.ext fun v => by
      change f (s2WeightLower k n (s2WeightRaise k n v)) = s2DiracEigSq k n • f v
      rw [show s2WeightLower k n (s2WeightRaise k n v) = s2DiracEigSq k n • v from
        Subtype.ext (su2LadderMinus_comp_plus_weight k n v.2), map_smul]
  have hpm : diracS2Plus k n ∘ₗ diracS2Minus k n = s2DiracEigSq k n • LinearMap.id :=
    LinearMap.ext fun g => LinearMap.ext fun v => by
      change g (s2WeightRaise k n (s2WeightLower k n v)) = s2DiracEigSq k n • g v
      rw [show s2WeightRaise k n (s2WeightLower k n v) = s2DiracEigSq k n • v from
        Subtype.ext (su2LadderPlus_comp_minus_weight k n v.2), map_smul]
  refine ⟨hmp, hpm, LinearMap.ext fun ⟨f, g⟩ => Prod.ext ?_ ?_⟩
  · exact LinearMap.congr_fun hmp f
  · exact LinearMap.congr_fun hpm g

/-- Linear equivalence `(M →ₗ[ℂ] N) ≃ₗ[ℂ] N` induced by any 1D equivalence `M ≃ₗ[ℂ] ℂ`. -/
def linMapEquivOfEquivComplex {M N : Type*}
    [AddCommMonoid M] [Module ℂ M] [AddCommMonoid N] [Module ℂ N]
    (e : M ≃ₗ[ℂ] ℂ) : (M →ₗ[ℂ] N) ≃ₗ[ℂ] N where
  toFun f := f (e.symm 1)
  invFun y :=
    { toFun := fun x => e x • y
      map_add' := fun _ _ => by rw [map_add, add_smul]
      map_smul' := fun c x => by rw [map_smul, smul_eq_mul, mul_smul]; rfl }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := LinearMap.ext fun x => by
    change e x • f (e.symm 1) = f x
    rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
  right_inv y := by change e (e.symm 1) • y = y; rw [e.apply_symm_apply, one_smul]

private lemma finrank_s2Sector (n : ℕ) (q : ℤ) :
    Module.finrank ℂ (s2WeightSpace n q →ₗ[ℂ] SU2SpinSpace n) =
      if s2HasWeight n q then n + 1 else 0 := by
  by_cases hw : s2HasWeight n q
  · let e := linMapEquivOfEquivComplex (N := SU2SpinSpace n) (s2WeightSpaceEquiv n q hw)
    rw [if_pos hw, e.finrank_eq, finrank_su2SpinSpace]
  · have hsub : Subsingleton (s2WeightSpace n q) := s2WeightSpace_subsingleton_of_not n q hw
    have : Subsingleton (s2WeightSpace n q →ₗ[ℂ] SU2SpinSpace n) :=
      ⟨fun f g => LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    rw [if_neg hw, Module.finrank_zero_of_subsingleton]

theorem finrank_s2PosSector (k : ℤ) (n : ℕ) :
    Module.finrank ℂ (S2PosSector k n) = if s2HasWeight n (k - 1) then n + 1 else 0 :=
  finrank_s2Sector n (k - 1)

theorem finrank_s2NegSector (k : ℤ) (n : ℕ) :
    Module.finrank ℂ (S2NegSector k n) = if s2HasWeight n (k + 1) then n + 1 else 0 :=
  finrank_s2Sector n (k + 1)

lemma s2DiracEigSq_eq_zero_iff (k : ℤ) (n : ℕ) :
    s2DiracEigSq k n = 0 ↔ (n : ℤ) + 1 = |k| := by
  rw [s2DiracEigSq, div_eq_zero_iff]
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  rw [or_iff_left h4, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  have h1 : ((n : ℂ) + 1 = (k : ℂ)) ↔ (n : ℤ) + 1 = k := by exact_mod_cast Iff.rfl
  have h2 : ((n : ℂ) + 1 = -(k : ℂ)) ↔ (n : ℤ) + 1 = -k := by exact_mod_cast Iff.rfl
  rw [h1, h2]
  rcases le_or_gt 0 k with hk | hk
  · rw [abs_of_nonneg hk]; omega
  · rw [abs_of_neg hk]; omega

/-- Explicit linear equivalence `S2PosSector k n ≃ₗ[ℂ] S2NegSector k n` on every nonzero-eigenvalue sector. -/
def diracS2SectorEquiv (k : ℤ) (n : ℕ) (h : s2DiracEigSq k n ≠ 0) :
    S2PosSector k n ≃ₗ[ℂ] S2NegSector k n :=
  LinearEquiv.ofLinearMap (diracS2Plus k n) ((s2DiracEigSq k n)⁻¹ • diracS2Minus k n)
    (by rw [LinearMap.comp_smul, (diracS2_parthasarathy k n).2.1, smul_smul, inv_mul_cancel₀ h, one_smul])
    (by rw [LinearMap.smul_comp, (diracS2_parthasarathy k n).1, smul_smul, inv_mul_cancel₀ h, one_smul])

/-! ### 3. Exact Kernel Dimensions, 2D Atiyah–Singer Index, and McKean–Singer Supertrace -/

/-- If all factors `K i` of a dependent product except at most `i₀` are `Subsingleton`, then
`Module.finrank ℂ (∀ i, K i) = Module.finrank ℂ (K i₀)`. -/
theorem finrank_pi_of_subsingleton_except {ι : Type*} [DecidableEq ι] {K : ι → Type*}
    [∀ i, AddCommMonoid (K i)] [∀ i, Module ℂ (K i)]
    (i₀ : ι) (hsub : ∀ i, i ≠ i₀ → Subsingleton (K i)) :
    Module.finrank ℂ (∀ i, K i) = Module.finrank ℂ (K i₀) := by
  let e : (∀ i, K i) ≃ₗ[ℂ] K i₀ :=
    { toFun := fun f => f i₀
      invFun := fun y i => if h : i = i₀ then h ▸ y else 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => funext fun i => by
        by_cases h : i = i₀
        · subst h; simp
        · simp only [dif_neg h]; have := hsub i h; exact Subsingleton.elim _ _
      right_inv := fun y => by simp }
  exact e.finrank_eq

/-- If every factor `K i` of a dependent product is `Subsingleton`, then `Module.finrank ℂ (∀ i, K i) = 0`. -/
theorem finrank_pi_of_all_subsingleton {ι : Type*} {K : ι → Type*}
    [∀ i, AddCommMonoid (K i)] [∀ i, Module ℂ (K i)]
    (hsub : ∀ i, Subsingleton (K i)) :
    Module.finrank ℂ (∀ i, K i) = 0 := by
  have : Subsingleton (∀ i, K i) := ⟨fun f g => funext fun i => (hsub i).elim _ _⟩
  exact Module.finrank_zero_of_subsingleton

private lemma ker_diracS2Plus_subsingleton (k : ℤ) (n : ℕ) (h : ¬ (0 < k ∧ (n : ℤ) + 1 = k)) :
    Subsingleton (LinearMap.ker (diracS2Plus k n)) := by
  by_cases hlam : s2DiracEigSq k n = 0
  · have hn : (n : ℤ) + 1 = |k| := (s2DiracEigSq_eq_zero_iff k n).mp hlam
    have hpos0 : Module.finrank ℂ (S2PosSector k n) = 0 := by
      rw [finrank_s2PosSector, if_neg]; intro ⟨habs, _⟩
      rcases lt_trichotomy 0 k with hk | rfl | hk
      · rw [abs_of_pos hk] at hn; exact h ⟨hk, hn⟩
      · simp at hn; omega
      · rw [abs_of_neg hk] at hn; rw [abs_of_neg (by omega)] at habs; omega
    have : Subsingleton (S2PosSector k n) := Module.finrank_zero_iff.mp hpos0
    exact ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  · exact ⟨fun a b => Subtype.ext <| (diracS2SectorEquiv k n hlam).injective <| by
      change diracS2Plus k n a.1 = diracS2Plus k n b.1; rw [a.2, b.2]⟩

private lemma ker_diracS2Minus_subsingleton (k : ℤ) (n : ℕ) (h : ¬ (k < 0 ∧ (n : ℤ) + 1 = -k)) :
    Subsingleton (LinearMap.ker (diracS2Minus k n)) := by
  by_cases hlam : s2DiracEigSq k n = 0
  · have hn : (n : ℤ) + 1 = |k| := (s2DiracEigSq_eq_zero_iff k n).mp hlam
    have hneg0 : Module.finrank ℂ (S2NegSector k n) = 0 := by
      rw [finrank_s2NegSector, if_neg]; intro ⟨habs, _⟩
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · rw [abs_of_neg hk] at hn; exact h ⟨hk, hn⟩
      · simp at hn; omega
      · rw [abs_of_pos hk] at hn; rw [abs_of_pos (by omega)] at habs; omega
    have : Subsingleton (S2NegSector k n) := Module.finrank_zero_iff.mp hneg0
    exact ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  · have hz : ∀ x : LinearMap.ker (diracS2Minus k n), x.1 = 0 := fun x => by
      have hcomp := LinearMap.congr_fun (diracS2_parthasarathy k n).2.1 x.1
      have hx : diracS2Minus k n x.1 = 0 := x.2
      simp only [LinearMap.comp_apply, hx, map_zero, LinearMap.smul_apply, LinearMap.id_apply] at hcomp
      exact (smul_eq_zero.mp hcomp.symm).resolve_left hlam
    exact ⟨fun a b => Subtype.ext ((hz a).trans (hz b).symm)⟩

theorem finrank_ker_diracS2Plus (k : ℤ) (n : ℕ) :
    Module.finrank ℂ (LinearMap.ker (diracS2Plus k n)) =
      if 0 < k ∧ (n : ℤ) + 1 = k then k.toNat else 0 := by
  by_cases h : 0 < k ∧ (n : ℤ) + 1 = k
  · rw [if_pos h]
    have hneg0 : Module.finrank ℂ (S2NegSector k n) = 0 := by
      rw [finrank_s2NegSector, if_neg]; intro ⟨habs, _⟩; rw [abs_of_pos (by omega)] at habs; omega
    have : Subsingleton (S2NegSector k n) := Module.finrank_zero_iff.mp hneg0
    have hker : LinearMap.ker (diracS2Plus k n) = ⊤ :=
      Submodule.eq_top_iff'.mpr fun _ => Subsingleton.elim _ 0
    rw [hker, finrank_top, finrank_s2PosSector, if_pos ⟨by rw [abs_of_nonneg (by omega)]; omega, ⟨0, by omega⟩⟩]
    omega
  · rw [if_neg h]; have := ker_diracS2Plus_subsingleton k n h; exact Module.finrank_zero_of_subsingleton

theorem finrank_ker_diracS2Minus (k : ℤ) (n : ℕ) :
    Module.finrank ℂ (LinearMap.ker (diracS2Minus k n)) =
      if k < 0 ∧ (n : ℤ) + 1 = -k then (-k).toNat else 0 := by
  by_cases h : k < 0 ∧ (n : ℤ) + 1 = -k
  · rw [if_pos h]
    have hpos0 : Module.finrank ℂ (S2PosSector k n) = 0 := by
      rw [finrank_s2PosSector, if_neg]; intro ⟨habs, _⟩; rw [abs_of_neg (by omega)] at habs; omega
    have : Subsingleton (S2PosSector k n) := Module.finrank_zero_iff.mp hpos0
    have hker : LinearMap.ker (diracS2Minus k n) = ⊤ :=
      Submodule.eq_top_iff'.mpr fun _ => Subsingleton.elim _ 0
    rw [hker, finrank_top, finrank_s2NegSector, if_pos ⟨by rw [abs_of_nonpos (by omega)]; omega, ⟨n, by omega⟩⟩]
    omega
  · rw [if_neg h]; have := ker_diracS2Minus_subsingleton k n h; exact Module.finrank_zero_of_subsingleton

/-- Truncated harmonic spinor spaces and chiral Dirac operators on `S²` up to spin cutoff `N`. -/
abbrev S2PosTrunc (k : ℤ) (N : ℕ) : Type _ := ∀ n : Fin (N + 1), S2PosSector k n.1
abbrev S2NegTrunc (k : ℤ) (N : ℕ) : Type _ := ∀ n : Fin (N + 1), S2NegSector k n.1

def diracS2PlusTrunc (k : ℤ) (N : ℕ) : S2PosTrunc k N →ₗ[ℂ] S2NegTrunc k N :=
  ⟨⟨fun ψ n => diracS2Plus k n.1 (ψ n), fun _ _ => funext fun _ => map_add _ _ _⟩,
   fun _ _ => funext fun _ => by simp⟩

def diracS2MinusTrunc (k : ℤ) (N : ℕ) : S2NegTrunc k N →ₗ[ℂ] S2PosTrunc k N :=
  ⟨⟨fun ψ n => diracS2Minus k n.1 (ψ n), fun _ _ => funext fun _ => map_add _ _ _⟩,
   fun _ _ => funext fun _ => by simp⟩

private lemma finrank_ker_diracS2PlusTrunc_eq_sum (k : ℤ) (N : ℕ) :
    Module.finrank ℂ (LinearMap.ker (diracS2PlusTrunc k N)) =
      ∑ n : Fin (N + 1), Module.finrank ℂ (LinearMap.ker (diracS2Plus k n.1)) := by
  let e : LinearMap.ker (diracS2PlusTrunc k N) ≃ₗ[ℂ] (∀ n : Fin (N + 1), LinearMap.ker (diracS2Plus k n.1)) :=
    ⟨⟨⟨fun ⟨x, hx⟩ n => ⟨x n, congrFun hx n⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
     fun y => ⟨fun n => (y n).1, funext fun n => (y n).2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [e.finrank_eq]
  by_cases h : 0 < k ∧ (k - 1).toNat < N + 1
  · let n₀ : Fin (N + 1) := ⟨(k - 1).toNat, h.2⟩
    have hsub : ∀ n : Fin (N + 1), n ≠ n₀ → Subsingleton (LinearMap.ker (diracS2Plus k n.1)) :=
      fun n hne => ker_diracS2Plus_subsingleton k n.1 fun ⟨_, hnk⟩ => hne (Fin.ext (by dsimp [n₀]; omega))
    rw [finrank_pi_of_subsingleton_except n₀ hsub, Finset.sum_eq_single n₀
      (fun n _ hne => by have := hsub n hne; exact Module.finrank_zero_of_subsingleton)
      (fun hm => absurd (Finset.mem_univ _) hm)]
  · have hsub : ∀ n : Fin (N + 1), Subsingleton (LinearMap.ker (diracS2Plus k n.1)) :=
      fun n => ker_diracS2Plus_subsingleton k n.1 fun ⟨hk, hnk⟩ => h ⟨hk, by omega⟩
    rw [finrank_pi_of_all_subsingleton hsub]
    exact (Finset.sum_eq_zero fun n _ => by have := hsub n; exact Module.finrank_zero_of_subsingleton).symm

private lemma finrank_ker_diracS2MinusTrunc_eq_sum (k : ℤ) (N : ℕ) :
    Module.finrank ℂ (LinearMap.ker (diracS2MinusTrunc k N)) =
      ∑ n : Fin (N + 1), Module.finrank ℂ (LinearMap.ker (diracS2Minus k n.1)) := by
  let e : LinearMap.ker (diracS2MinusTrunc k N) ≃ₗ[ℂ] (∀ n : Fin (N + 1), LinearMap.ker (diracS2Minus k n.1)) :=
    ⟨⟨⟨fun ⟨x, hx⟩ n => ⟨x n, congrFun hx n⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
     fun y => ⟨fun n => (y n).1, funext fun n => (y n).2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [e.finrank_eq]
  by_cases h : k < 0 ∧ (-k - 1).toNat < N + 1
  · let n₀ : Fin (N + 1) := ⟨(-k - 1).toNat, h.2⟩
    have hsub : ∀ n : Fin (N + 1), n ≠ n₀ → Subsingleton (LinearMap.ker (diracS2Minus k n.1)) :=
      fun n hne => ker_diracS2Minus_subsingleton k n.1 fun ⟨_, hnk⟩ => hne (Fin.ext (by dsimp [n₀]; omega))
    rw [finrank_pi_of_subsingleton_except n₀ hsub, Finset.sum_eq_single n₀
      (fun n _ hne => by have := hsub n hne; exact Module.finrank_zero_of_subsingleton)
      (fun hm => absurd (Finset.mem_univ _) hm)]
  · have hsub : ∀ n : Fin (N + 1), Subsingleton (LinearMap.ker (diracS2Minus k n.1)) :=
      fun n => ker_diracS2Minus_subsingleton k n.1 fun ⟨hk, hnk⟩ => h ⟨hk, by omega⟩
    rw [finrank_pi_of_all_subsingleton hsub]
    exact (Finset.sum_eq_zero fun n _ => by have := hsub n; exact Module.finrank_zero_of_subsingleton).symm

/-- **2D Atiyah–Singer Index Theorem on `S² = SU(2)/U(1)` with Monopole Bundle `O(k)`:**
for EVERY `k : ℤ` and every cutoff `N` with `|k| ≤ N + 1`,
`dim ker(D_k⁺) = max(k, 0)`, `dim ker(D_k⁻) = max(-k, 0)`, and `ind(D_k) = k`. -/
theorem s2_monopole_dirac_index (k : ℤ) (N : ℕ) (hN : k.natAbs ≤ N + 1) :
    Module.finrank ℂ (LinearMap.ker (diracS2PlusTrunc k N)) = (if 0 ≤ k then k.toNat else 0) ∧
    Module.finrank ℂ (LinearMap.ker (diracS2MinusTrunc k N)) = (if k ≤ 0 then (-k).toNat else 0) ∧
    (Module.finrank ℂ (LinearMap.ker (diracS2PlusTrunc k N)) : ℤ) -
      (Module.finrank ℂ (LinearMap.ker (diracS2MinusTrunc k N)) : ℤ) = k := by
  have hkerP : Module.finrank ℂ (LinearMap.ker (diracS2PlusTrunc k N)) =
      if 0 ≤ k then k.toNat else 0 := by
    rw [finrank_ker_diracS2PlusTrunc_eq_sum]
    simp_rw [finrank_ker_diracS2Plus]
    rcases lt_trichotomy 0 k with hk | rfl | hk
    · rw [if_pos (le_of_lt hk)]
      let n₀ : Fin (N + 1) := ⟨(k - 1).toNat, by omega⟩
      rw [Finset.sum_eq_single n₀ (fun n _ hne => if_neg fun ⟨_, hnk⟩ => hne (Fin.ext (by dsimp [n₀]; omega)))
        (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨hk, by dsimp [n₀]; omega⟩]
    · simp
    · rw [if_neg (by omega)]; exact Finset.sum_eq_zero fun _ _ => if_neg (by omega)
  have hkerM : Module.finrank ℂ (LinearMap.ker (diracS2MinusTrunc k N)) =
      if k ≤ 0 then (-k).toNat else 0 := by
    rw [finrank_ker_diracS2MinusTrunc_eq_sum]
    simp_rw [finrank_ker_diracS2Minus]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · rw [if_pos (le_of_lt hk)]
      let n₀ : Fin (N + 1) := ⟨(-k - 1).toNat, by omega⟩
      rw [Finset.sum_eq_single n₀ (fun n _ hne => if_neg fun ⟨_, hnk⟩ => hne (Fin.ext (by dsimp [n₀]; omega)))
        (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨hk, by dsimp [n₀]; omega⟩]
    · simp
    · rw [if_neg (by omega)]; exact Finset.sum_eq_zero fun _ _ => if_neg (by omega)
  refine ⟨hkerP, hkerM, ?_⟩
  rw [hkerP, hkerM]
  split_ifs <;> omega

/-- **Exact 2D McKean–Singer Heat-Kernel Supertrace on `S²`:**
for EVERY `k : ℤ`, every cutoff `N` with `|k| ≤ N + 1`, and every `t : ℝ`,
`∑_{n ≤ N} exp(-t λ²_{n,k}) · (dim S⁺_{k,n} - dim S⁻_{k,n}) = k`. -/
theorem s2_mckean_singer_supertrace (k : ℤ) (N : ℕ) (hN : k.natAbs ≤ N + 1) (t : ℝ) :
    ∑ n : Fin (N + 1), Complex.exp (-(t : ℂ) * s2DiracEigSq k n.1) *
      ((Module.finrank ℂ (S2PosSector k n.1) : ℂ) - (Module.finrank ℂ (S2NegSector k n.1) : ℂ)) =
      (k : ℂ) := by
  have hterm : ∀ n : Fin (N + 1),
      Complex.exp (-(t : ℂ) * s2DiracEigSq k n.1) *
        ((Module.finrank ℂ (S2PosSector k n.1) : ℂ) - (Module.finrank ℂ (S2NegSector k n.1) : ℂ)) =
      ((Module.finrank ℂ (LinearMap.ker (diracS2Plus k n.1)) : ℂ) -
        (Module.finrank ℂ (LinearMap.ker (diracS2Minus k n.1)) : ℂ)) := fun n => by
    by_cases hlam : s2DiracEigSq k n.1 = 0
    · rw [hlam, mul_zero, Complex.exp_zero, one_mul]
      have hn : (n.1 : ℤ) + 1 = |k| := (s2DiracEigSq_eq_zero_iff k n.1).mp hlam
      rw [finrank_s2PosSector, finrank_s2NegSector, finrank_ker_diracS2Plus, finrank_ker_diracS2Minus]
      rcases lt_trichotomy 0 k with hk | rfl | hk
      · have hnk : (n.1 : ℤ) + 1 = k := by rwa [abs_of_pos hk] at hn
        rw [if_pos ⟨by rw [abs_of_nonneg (by omega)]; omega, ⟨0, by omega⟩⟩,
          if_neg (fun ⟨habs, _⟩ => by rw [abs_of_pos (by omega)] at habs; omega),
          if_pos ⟨hk, hnk⟩, if_neg (by omega)]
        have : n.1 + 1 = k.toNat := by omega
        rw [this]
      · simp at hn; omega
      · have hnk : (n.1 : ℤ) + 1 = -k := by rwa [abs_of_neg hk] at hn
        rw [if_neg (fun ⟨habs, _⟩ => by rw [abs_of_neg (by omega)] at habs; omega),
          if_pos ⟨by rw [abs_of_nonpos (by omega)]; omega, ⟨n.1, by omega⟩⟩,
          if_neg (by omega), if_pos ⟨hk, hnk⟩]
        have : n.1 + 1 = (-k).toNat := by omega
        rw [this]
    · have heq := (diracS2SectorEquiv k n.1 hlam).finrank_eq
      rw [heq, sub_self, mul_zero, finrank_ker_diracS2Plus, finrank_ker_diracS2Minus,
        if_neg (fun ⟨hk, hnk⟩ => hlam ((s2DiracEigSq_eq_zero_iff k n.1).mpr (by rw [abs_of_pos hk]; exact hnk))),
        if_neg (fun ⟨hk, hnk⟩ => hlam ((s2DiracEigSq_eq_zero_iff k n.1).mpr (by rw [abs_of_neg hk]; exact hnk))),
        sub_self]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hind := (s2_monopole_dirac_index k N hN).2.2
  have hP : ∑ n : Fin (N + 1), (Module.finrank ℂ (LinearMap.ker (diracS2Plus k n.1)) : ℂ) =
      (Module.finrank ℂ (LinearMap.ker (diracS2PlusTrunc k N)) : ℂ) := by
    rw [finrank_ker_diracS2PlusTrunc_eq_sum, Nat.cast_sum]
  have hM : ∑ n : Fin (N + 1), (Module.finrank ℂ (LinearMap.ker (diracS2Minus k n.1)) : ℂ) =
      (Module.finrank ℂ (LinearMap.ker (diracS2MinusTrunc k N)) : ℂ) := by
    rw [finrank_ker_diracS2MinusTrunc_eq_sum, Nat.cast_sum]
  rw [hP, hM]; exact_mod_cast hind

/-- Concrete sanity checks for `S²` monopole Dirac spectra at `k = -2, -1, 0, 1, 2`. -/
theorem s2_monopole_dirac_sanity :
    (Module.finrank ℂ (LinearMap.ker (diracS2PlusTrunc 0 4)) = 0 ∧
      Module.finrank ℂ (LinearMap.ker (diracS2MinusTrunc 0 4)) = 0) ∧
    (Module.finrank ℂ (LinearMap.ker (diracS2PlusTrunc 1 4)) = 1 ∧
      Module.finrank ℂ (LinearMap.ker (diracS2MinusTrunc 1 4)) = 0) ∧
    (Module.finrank ℂ (LinearMap.ker (diracS2PlusTrunc 2 4)) = 2 ∧
      Module.finrank ℂ (LinearMap.ker (diracS2MinusTrunc 2 4)) = 0) ∧
    (Module.finrank ℂ (LinearMap.ker (diracS2PlusTrunc (-1) 4)) = 0 ∧
      Module.finrank ℂ (LinearMap.ker (diracS2MinusTrunc (-1) 4)) = 1) ∧
    (Module.finrank ℂ (LinearMap.ker (diracS2PlusTrunc (-2) 4)) = 0 ∧
      Module.finrank ℂ (LinearMap.ker (diracS2MinusTrunc (-2) 4)) = 2) := by
  have h0 := s2_monopole_dirac_index 0 4 (by decide)
  have h1 := s2_monopole_dirac_index 1 4 (by decide)
  have h2 := s2_monopole_dirac_index 2 4 (by decide)
  have hm1 := s2_monopole_dirac_index (-1) 4 (by decide)
  have hm2 := s2_monopole_dirac_index (-2) 4 (by decide)
  exact ⟨⟨by simpa using h0.1, by simpa using h0.2.1⟩,
    ⟨by simpa using h1.1, by simpa using h1.2.1⟩,
    ⟨by simpa using h2.1, by simpa using h2.2.1⟩,
    ⟨by simpa using hm1.1, by simpa using hm1.2.1⟩,
    ⟨by simpa using hm2.1, by simpa using hm2.2.1⟩⟩

end

end EverythingIsALie.Topology.HomogeneousDiracIndex
