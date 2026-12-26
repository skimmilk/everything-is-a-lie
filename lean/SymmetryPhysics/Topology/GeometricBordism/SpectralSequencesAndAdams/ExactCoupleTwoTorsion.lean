/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.TowerConvergence
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Odd-Order Torsion and Two-Torsion Exact-Couple Convergence

Provides the purely algebraic convergence infrastructure for 2-primary Adams-type exact couples
over `ℤ` where the `E₁`-page is killed by `2` (`IsTwoTorsionE1 C`), handling spectra with
odd-order torsion (for which `lim_r D^{s+1+r, n+s+r}` need not vanish):

1. `IsOddTorsion x`: `∃ m : ℕ, Odd m ∧ (m : ℤ) • x = 0`, with closure lemmas and the
   Noetherian–Nakayama intersection theorem `isOddTorsion_iff_forall_two_pow_dvd` for every
   finitely generated `ℤ`-module `M`:
   `(∀ r : ℕ, ∃ y : M, (2 ^ r : ℤ) • y = x) ↔ IsOddTorsion x`.
2. `oddTorsion_mem_range_iIter` and `oddTorsion_mem_filtration`: if `IsTwoTorsionE1 C`, every
   odd-order torsion element lifts arbitrarily far up the tower (`odd torsion ⊆ ⋂_s F^s`).
3. `filtrationToEInfty_bijective_of_twoTorsion`: if `IsHalfPlane C`, `IsTwoTorsionE1 C`, and
   `⋂_r im(i^r)` on `D (s + 1) (n + s)` consists of odd-order torsion, then
   `filtrationToEInfty C n s : filtrationGraded C n s →ₗ[ℤ] pageEInfty C s (n + s)` is bijective.
4. Concrete witnesses: `zmod3ExactCouple` (demonstrating non-vanishing `lim` where the
   `2`-torsion criterion still gives bijective `filtrationToEInfty`) and
   `int_prod_zmod3_two_pow_dvd_sanity` (`ℤ × ZMod 3`).
-/

noncomputable section

universe v

namespace SymmetryPhysics.Topology.GeometricBordism.AdamsTwoTorsion

open SymmetryPhysics.Topology.GeometricBordism.ExactCouple
open SymmetryPhysics.Topology.GeometricBordism.TowerConvergence
open BigradedExactCouple

/-! ### 1. Odd-Order Torsion and the Finitely Generated 2-Divisibility Theorem -/

section OddTorsion

/-- An element of an additive abelian group is odd-order torsion if killed by some odd `m : ℕ`. -/
def IsOddTorsion {M : Type*} [AddCommGroup M] (x : M) : Prop :=
  ∃ m : ℕ, Odd m ∧ (m : ℤ) • x = 0

lemma isOddTorsion_zero {M : Type*} [AddCommGroup M] : IsOddTorsion (0 : M) :=
  ⟨1, odd_one, smul_zero _⟩

lemma IsOddTorsion.neg {M : Type*} [AddCommGroup M] {x : M} (hx : IsOddTorsion x) :
    IsOddTorsion (-x) := by
  rcases hx with ⟨m, hm, hmx⟩
  exact ⟨m, hm, by rw [smul_neg, hmx, neg_zero]⟩

lemma IsOddTorsion.add {M : Type*} [AddCommGroup M] {x y : M}
    (hx : IsOddTorsion x) (hy : IsOddTorsion y) : IsOddTorsion (x + y) := by
  rcases hx with ⟨m₁, hm₁, h₁⟩
  rcases hy with ⟨m₂, hm₂, h₂⟩
  refine ⟨m₁ * m₂, hm₁.mul hm₂, ?_⟩
  rw [Nat.cast_mul, smul_add, mul_comm (m₁ : ℤ) (m₂ : ℤ), mul_smul, h₁, smul_zero, zero_add,
    mul_comm (m₂ : ℤ) (m₁ : ℤ), mul_smul, h₂, smul_zero]

lemma IsOddTorsion.eq_zero_of_two_smul {M : Type*} [AddCommGroup M] {x : M}
    (hx : IsOddTorsion x) (h2 : (2 : ℤ) • x = 0) : x = 0 := by
  rcases hx with ⟨m, ⟨k, rfl⟩, hmx⟩
  have h1 : (2 * k + 1 : ℤ) • x = 0 := by simpa using hmx
  rw [add_smul, one_smul, mul_comm (2 : ℤ) (k : ℤ), mul_smul, h2, smul_zero, zero_add] at h1
  exact h1

lemma IsOddTorsion.two_pow_dvd {M : Type*} [AddCommGroup M] {x : M}
    (hx : IsOddTorsion x) (r : ℕ) : ∃ y : M, (2 ^ r : ℤ) • y = x := by
  rcases hx with ⟨m, hm, hmx⟩
  have hcop : IsCoprime (2 ^ r : ℤ) (m : ℤ) := by
    have hnat : Nat.Coprime (2 ^ r) m := (Nat.coprime_two_left.mpr hm).pow_left r
    simpa [Nat.cast_pow] using hnat.isCoprime
  rcases hcop with ⟨a, b, hab⟩
  refine ⟨a • x, ?_⟩
  have hbm : (b * (m : ℤ)) • x = 0 := by rw [mul_smul, hmx, smul_zero]
  calc (2 ^ r : ℤ) • (a • x) = (a * 2 ^ r : ℤ) • x := by rw [smul_smul, mul_comm]
    _ = (a * 2 ^ r : ℤ) • x + (b * (m : ℤ)) • x := by rw [hbm, add_zero]
    _ = (a * 2 ^ r + b * m : ℤ) • x := by rw [add_smul]
    _ = (1 : ℤ) • x := by rw [hab]
    _ = x := one_smul ℤ x

private lemma two_smul_iInf_eq_self_of_noetherian (M : Type*) [AddCommGroup M]
    [IsNoetherian ℤ M] :
    let N : Submodule ℤ M := ⨅ r : ℕ, LinearMap.range ((2 ^ r : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))
    N ≤ (Ideal.span {(2 : ℤ)}) • N := by
  intro N
  let K : ℕ →o Submodule ℤ M :=
    { toFun := fun r => LinearMap.ker ((2 ^ r : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))
      monotone' := fun r₁ r₂ h x hx => by
        change (2 ^ r₁ : ℤ) • x = 0 at hx
        change (2 ^ r₂ : ℤ) • x = 0
        rw [← Nat.add_sub_of_le h, pow_add, mul_comm, mul_smul, hx, smul_zero] }
  obtain ⟨r₀, hr₀⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherian ℤ M› K
  intro x hx
  have hx_all : ∀ r : ℕ, x ∈ LinearMap.range ((2 ^ r : ℤ) • (LinearMap.id : M →ₗ[ℤ] M)) :=
    (Submodule.mem_iInf _).mp hx
  rcases hx_all (r₀ + 1) with ⟨z, hz⟩
  have hzx : (2 ^ (r₀ + 1) : ℤ) • z = x := hz
  let y : M := (2 ^ r₀ : ℤ) • z
  have hy_mem : y ∈ N := by
    rw [Submodule.mem_iInf]; intro k
    rcases hx_all (r₀ + k + 1) with ⟨w, hw⟩
    have hwx : (2 ^ (r₀ + k + 1) : ℤ) • w = x := hw
    have hker : z - (2 ^ k : ℤ) • w ∈ K (r₀ + 1) := by
      change (2 ^ (r₀ + 1) : ℤ) • (z - (2 ^ k : ℤ) • w) = 0
      rw [smul_sub, hzx, smul_smul, ← pow_add,
        show r₀ + 1 + k = r₀ + k + 1 by omega, hwx, sub_self]
    rw [← hr₀ (r₀ + 1) (Nat.le_succ r₀)] at hker
    have h0 : (2 ^ r₀ : ℤ) • (z - (2 ^ k : ℤ) • w) = 0 := hker
    rw [smul_sub, sub_eq_zero] at h0
    refine ⟨(2 ^ r₀ : ℤ) • w, ?_⟩
    change (2 ^ k : ℤ) • ((2 ^ r₀ : ℤ) • w) = y
    rw [smul_smul, mul_comm, ← smul_smul, ← h0]
  have h2y : (2 : ℤ) • y = x := by
    change (2 : ℤ) • ((2 ^ r₀ : ℤ) • z) = x
    rw [smul_smul, ← pow_succ', hzx]
  rw [← h2y]
  exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton (2 : ℤ))) hy_mem

/-- **Finitely Generated 2-Divisibility Theorem:** in any finitely generated `ℤ`-module `M`,
the intersection `⋂_r 2^r M` equals the odd-order torsion subgroup of `M`. -/
theorem isOddTorsion_iff_forall_two_pow_dvd {M : Type*} [AddCommGroup M]
    [Module.Finite ℤ M] (x : M) :
    (∀ r : ℕ, ∃ y : M, (2 ^ r : ℤ) • y = x) ↔ IsOddTorsion x := by
  refine ⟨fun hdiv => ?_, fun hodd r => hodd.two_pow_dvd r⟩
  have : IsNoetherianRing ℤ :=
    ⟨fun I => by
      obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
      rw [ha]; exact Submodule.fg_span_singleton a⟩
  have : IsNoetherian ℤ M := isNoetherian_of_isNoetherianRing_of_finite ℤ M
  let N : Submodule ℤ M := ⨅ r : ℕ, LinearMap.range ((2 ^ r : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))
  have hfg : N.FG := IsNoetherian.noetherian N
  have hle : N ≤ (Ideal.span {(2 : ℤ)}) • N := two_smul_iInf_eq_self_of_noetherian M
  obtain ⟨r, hr_sub, hr_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (Ideal.span {(2 : ℤ)}) N hfg hle
  rw [Ideal.mem_span_singleton] at hr_sub
  rcases hr_sub with ⟨c, hc⟩
  have hxN : x ∈ N := (Submodule.mem_iInf _).mpr hdiv
  have hrx : r • x = 0 := hr_ann x hxN
  have hr_eq : r = 2 * c + 1 := by omega
  have hodd : Odd r.natAbs := Nat.odd_iff.mpr (by omega)
  refine ⟨r.natAbs, hodd, ?_⟩
  rcases Int.natAbs_eq r with hpos | hneg
  · rw [← hpos]; exact hrx
  · have hpos' : (r.natAbs : ℤ) = -r := by omega
    rw [hpos', neg_smul, hrx, neg_zero]

end OddTorsion

/-! ### 2. Two-Torsion Exact Couples and Convergence Without `lim = 0` -/

section TwoTorsionCouple

/-- The `E₁`-page of a `ℤ`-exact couple is killed by `2`. -/
def IsTwoTorsionE1 (C : BigradedExactCouple.{0, v} ℤ 0) : Prop :=
  ∀ (s t : ℤ) (e : C.E s t), (2 : ℤ) • e = 0

private lemma linearMap_map_zsmul {M N : Type v} [AddCommGroup M] [AddCommGroup N]
    {mM : Module ℤ M} {mN : Module ℤ N} (f : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) M N _ _ mM mN)
    (c : ℤ) (x : M) : f (c • x) = c • f x :=
  AddMonoidHom.map_zsmul f.toAddMonoidHom c x

private lemma dCast_map_zsmul (C : BigradedExactCouple.{0, v} ℤ 0)
    {s₁ t₁ s₂ t₂ : ℤ} (hs : s₁ = s₂) (ht : t₁ = t₂) (c : ℤ) (x : C.D s₁ t₁) :
    C.dCast hs ht (c • x) = c • C.dCast hs ht x := by
  subst hs; subst ht; rfl

/-- If `IsTwoTorsionE1 C` and `x ∈ D s₀ t₀` is killed by an odd `m : ℕ`, then `x` lifts along
`i^k : D (s₀ + k) (t₀ + k) → D s₀ t₀` to an element also killed by `m`. -/
lemma exists_lift_odd_smul_eq_zero (C : BigradedExactCouple.{0, v} ℤ 0)
    (h2 : IsTwoTorsionE1 C) {m : ℕ} (hm : Odd m) (s₀ t₀ : ℤ) (x : C.D s₀ t₀)
    (hmx : (m : ℤ) • x = 0) (k : ℕ) :
    ∃ y : C.D (s₀ + k) (t₀ + k), C.iIter k s₀ t₀ y = x ∧ (m : ℤ) • y = 0 := by
  induction k generalizing s₀ t₀ x with
  | zero =>
    refine ⟨C.dCast (by omega) (by omega) x, ?_, ?_⟩
    · change C.dCast (by omega) (by omega) (C.dCast (by omega) (by omega) x) = x; simp
    · rw [← dCast_map_zsmul, hmx, map_zero]
  | succ k ih =>
    have hjx : C.j₀ s₀ t₀ x = 0 := by
      have hm_j : (m : ℤ) • C.j₀ s₀ t₀ x = 0 := by
        rw [← linearMap_map_zsmul (C.j₀ s₀ t₀), hmx, map_zero]
      exact IsOddTorsion.eq_zero_of_two_smul ⟨m, hm, hm_j⟩ (h2 s₀ t₀ _)
    have hx_im : ∃ z, C.i s₀ t₀ z = x := (SetLike.ext_iff.mp (C.exact_ij₀ s₀ t₀) x).mpr hjx
    rcases hx_im with ⟨z, hz⟩
    have hm_iz : C.i s₀ t₀ ((m : ℤ) • z) = 0 := by
      rw [linearMap_map_zsmul (C.i s₀ t₀), hz, hmx]
    have hm_ker : ∃ e, C.k s₀ (t₀ + 1) e = (m : ℤ) • z :=
      (SetLike.ext_iff.mp (C.exact_ki s₀ t₀) ((m : ℤ) • z)).mpr hm_iz
    rcases hm_ker with ⟨e, he⟩
    let z' : C.D (s₀ + 1) (t₀ + 1) := z - C.k s₀ (t₀ + 1) e
    have hz' : C.i s₀ t₀ z' = x := by rw [map_sub, hz, C.i_comp_k, sub_zero]
    have h2ke : (2 : ℤ) • C.k s₀ (t₀ + 1) e = 0 := by
      rw [← linearMap_map_zsmul (C.k s₀ (t₀ + 1)), h2, map_zero]
    have hmz' : (m : ℤ) • z' = 0 := by
      rcases hm with ⟨a, rfl⟩
      have hodd_ke : ((2 * a + 1 : ℕ) : ℤ) • C.k s₀ (t₀ + 1) e = C.k s₀ (t₀ + 1) e := by
        push_cast
        rw [add_smul, one_smul, mul_comm (2 : ℤ) (a : ℤ), mul_smul, h2ke, smul_zero, zero_add]
      rw [smul_sub, hodd_ke, he, sub_self]
    obtain ⟨w, hw, hmw⟩ := ih (s₀ + 1) (t₀ + 1) z' hmz'
    refine ⟨C.dCast (by omega) (by omega) w, ?_, ?_⟩
    · rw [C.iIter_succ_left, dCast_dCast, dCast_self, hw, hz']
    · rw [← dCast_map_zsmul, hmw, map_zero]

/-- Under `IsTwoTorsionE1 C`, every odd-order torsion element lifts along `i^k` for all `k`. -/
theorem oddTorsion_mem_range_iIter (C : BigradedExactCouple.{0, v} ℤ 0)
    (h2 : IsTwoTorsionE1 C) (s₀ t₀ : ℤ) {x : C.D s₀ t₀} (hx : IsOddTorsion x) (k : ℕ) :
    ∃ y : C.D (s₀ + k) (t₀ + k), C.iIter k s₀ t₀ y = x := by
  rcases hx with ⟨m, hm, hmx⟩
  obtain ⟨y, hy, _⟩ := exists_lift_odd_smul_eq_zero C h2 hm s₀ t₀ x hmx k
  exact ⟨y, hy⟩

/-- Under `IsTwoTorsionE1 C`, every odd-order torsion element of `D 0 n` lies in `⋂_s F^s`. -/
theorem oddTorsion_mem_filtration (C : BigradedExactCouple.{0, v} ℤ 0)
    (h2 : IsTwoTorsionE1 C) (n : ℤ) {x : C.D 0 n} (hx : IsOddTorsion x) (s : ℕ) :
    x ∈ filtration C n s :=
  oddTorsion_mem_range_iIter C h2 0 n hx s

private lemma mem_range_j₀_of_k_eq_zero {R : Type*} [CommRing R]
    (C : BigradedExactCouple.{_, v} R 0) (s t : ℤ) {e : C.E s t} (hk : C.k s t e = 0) :
    ∃ x : C.D s t, C.j₀ s t x = e := by
  have : e ∈ LinearMap.range (C.j₀ s t) := by rw [C.exact_j₀k]; exact hk
  exact this

private lemma filtrationToEInfty_exists_preimage_of_j₀ {R : Type*} [CommRing R]
    (C : BigradedExactCouple.{_, v} R 0) (n : ℤ) (s : ℕ)
    (e : cyclesInfty C s (n + s)) (x : C.D s (n + s)) (hx : C.j₀ s (n + s) x = e.1) :
    ∃ q : filtrationGraded C n s, filtrationToEInfty C n s q = Submodule.Quotient.mk e := by
  let x₀ : C.D (0 + s) (n + s) := C.dCast (by omega) (by omega) x
  refine ⟨Submodule.Quotient.mk ⟨C.iIter s 0 n x₀, ⟨x₀, rfl⟩⟩, ?_⟩
  change filtrationToEInftyStage C n s ⟨C.iIter s 0 n x₀, ⟨x₀, rfl⟩⟩ = _
  rw [filtrationToEInftyStage_apply, filtrationToEInftyPre, LinearMap.comp_apply,
    Submodule.mkQ_apply]
  congr 1; apply Subtype.ext
  change C.j₀ s (n + s) (C.dCast (by omega) (by omega) x₀) = e.1
  simpa [x₀] using hx

private lemma mem_cyclesInfty_exists_iIter {R : Type*} [CommRing R]
    (C : BigradedExactCouple.{_, v} R 0) (s t : ℤ) {e : C.E s t}
    (he : e ∈ cyclesInfty C s t) (r : ℕ) :
    ∃ z : C.D (s + 1 + r) (t + r), C.iIter r (s + 1) t z = C.k s t e :=
  (Submodule.mem_iInf _).mp he r

/-- **Surjectivity of `filtrationToEInfty` under Odd-Torsion Intersection:**
if `IsTwoTorsionE1 C` and every element of `⋂_r im(i^r)` in `D (s + 1) (n + s)` is odd-order
torsion, then `filtrationToEInfty C n s` is surjective (even when `lim_r D ≠ 0`). -/
theorem filtrationToEInfty_surjective_of_twoTorsion (C : BigradedExactCouple.{0, v} ℤ 0)
    (h2 : IsTwoTorsionE1 C) (n : ℤ) (s : ℕ)
    (hodd : ∀ y : C.D (s + 1) (n + s),
      (∀ r : ℕ, ∃ z : C.D (s + 1 + r) (n + s + r), C.iIter r (s + 1) (n + s) z = y) →
      IsOddTorsion y) :
    Function.Surjective (filtrationToEInfty C n s) := by
  intro q
  refine Quotient.inductionOn' q fun ⟨e, he⟩ => ?_
  have hke_odd : IsOddTorsion (C.k s (n + s) e) :=
    hodd _ (fun r => mem_cyclesInfty_exists_iIter C s (n + s) he r)
  have hke_two : (2 : ℤ) • C.k s (n + s) e = 0 := by
    rw [← linearMap_map_zsmul (C.k s (n + s)), h2, map_zero]
  have hke0 : C.k s (n + s) e = 0 := hke_odd.eq_zero_of_two_smul hke_two
  obtain ⟨x, hx⟩ := mem_range_j₀_of_k_eq_zero C s (n + s) hke0
  exact filtrationToEInfty_exists_preimage_of_j₀ C n s ⟨e, he⟩ x hx

/-- **Bijectivity of `filtrationToEInfty` for Half-Plane 2-Torsion Exact Couples:**
gives bijectivity of `filtrationToEInfty C n s : F^s A_n / F^{s+1} A_n →ₗ[ℤ] E_∞^{s, n+s}`
whenever `⋂_r im(i^r) ⊆ odd torsion` at `D (s + 1) (n + s)`, with no `lim_r D = 0` hypothesis. -/
theorem filtrationToEInfty_bijective_of_twoTorsion (C : BigradedExactCouple.{0, v} ℤ 0)
    (hHP : IsHalfPlane C) (h2 : IsTwoTorsionE1 C) (n : ℤ) (s : ℕ)
    (hodd : ∀ y : C.D (s + 1) (n + s),
      (∀ r : ℕ, ∃ z : C.D (s + 1 + r) (n + s + r), C.iIter r (s + 1) (n + s) z = y) →
      IsOddTorsion y) :
    Function.Bijective (filtrationToEInfty C n s) :=
  ⟨filtrationToEInfty_injective C hHP n s,
   filtrationToEInfty_surjective_of_twoTorsion C h2 n s hodd⟩

/-- Additive equivalence `F^s A_n / F^{s+1} A_n ≃+ E_∞^{s, n+s}` under the 2-torsion criterion. -/
def filtrationAddEquivEInftyOfTwoTorsion (C : BigradedExactCouple.{0, v} ℤ 0)
    (hHP : IsHalfPlane C) (h2 : IsTwoTorsionE1 C) (n : ℤ) (s : ℕ)
    (hodd : ∀ y : C.D (s + 1) (n + s),
      (∀ r : ℕ, ∃ z : C.D (s + 1 + r) (n + s + r), C.iIter r (s + 1) (n + s) z = y) →
      IsOddTorsion y) :
    filtrationGraded C n s ≃+ pageEInfty C s (n + s) :=
  AddEquiv.ofBijective (filtrationToEInfty C n s).toAddMonoidHom
    (filtrationToEInfty_bijective_of_twoTorsion C hHP h2 n s hodd)

end TwoTorsionCouple

/-! ### 3. Concrete Non-Vacuous Sanity Witnesses (`H(ℤ/3)` and `ℤ × ℤ/3`) -/

section Witnesses

/-- Constant `ZMod 3` exact couple modeling the 2-primary Adams tower of `H(ℤ/3)`:
`D s t = PLift (t = s) → ZMod 3`, `E = 0`, `i` is the canonical identification. -/
def zmod3ExactCouple : BigradedExactCouple.{0, 0} ℤ 0 where
  D s t := PLift (t = s) → ZMod 3
  E _ _ := PUnit
  instAddD _ _ := inferInstance
  instModD _ _ := inferInstance
  instAddE _ _ := inferInstance
  instModE _ _ := inferInstance
  i s t :=
    { toFun := fun f h => f ⟨by have := h.down; omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  j _ _ := 0
  k _ _ := 0
  exact_ij s t := by
    ext f; simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.zero_apply, iff_true]
    exact ⟨fun h => f ⟨by have := h.down; omega⟩, rfl⟩
  exact_jk _ _ := by
    ext x; simp [Subsingleton.elim x 0]
  exact_ki s t := by
    ext f; simp only [LinearMap.range_zero, Submodule.mem_bot, LinearMap.mem_ker]
    refine ⟨fun h => by rw [h, map_zero], fun h => funext fun u => ?_⟩
    exact congrFun h ⟨by have := u.down; omega⟩

/-- Non-vacuous witness: `zmod3ExactCouple` has nontrivial `lim` in stem `0`, satisfies
`IsHalfPlane` and `IsTwoTorsionE1`, has `⋂_s F^s = odd torsion = ZMod 3`, and satisfies
bijectivity of `filtrationToEInfty` via `filtrationToEInfty_bijective_of_twoTorsion`. -/
theorem zmod3ExactCouple_sanity :
    IsHalfPlane zmod3ExactCouple ∧
    IsTwoTorsionE1 zmod3ExactCouple ∧
    ¬ Subsingleton (stemTower zmod3ExactCouple 1 1).lim ∧
    (∀ (n : ℤ) (s : ℕ), Function.Bijective (filtrationToEInfty zmod3ExactCouple n s)) ∧
    (∀ x : zmod3ExactCouple.D 0 0,
      (∀ s : ℕ, x ∈ filtration zmod3ExactCouple 0 s) ↔ IsOddTorsion x) := by
  have hHP : IsHalfPlane zmod3ExactCouple := fun _ _ _ => inferInstanceAs (Subsingleton PUnit)
  have h2 : IsTwoTorsionE1 zmod3ExactCouple := fun _ _ _ => rfl
  have h3zmod : ∀ a : ZMod 3, (3 : ℤ) • a = 0 := by decide
  have hall_odd : ∀ (s t : ℤ) (y : zmod3ExactCouple.D s t), IsOddTorsion y := fun _ _ y =>
    ⟨3, ⟨1, rfl⟩, funext fun u => h3zmod (y u)⟩
  have hlim_ne : ¬ Subsingleton (stemTower zmod3ExactCouple 1 1).lim := by
    intro hsub
    let c1Fun : ∀ r : ℕ, (stemTower zmod3ExactCouple 1 1).obj r := fun _ _ => (1 : ZMod 3)
    have hc1_mem : c1Fun ∈ (stemTower zmod3ExactCouple 1 1).lim := by
      rw [InverseTower.mem_lim_iff]; intro r; funext u
      have hdcast : ∀ {a b c d : ℤ} (ha : a = c) (hb : b = d)
          (f : zmod3ExactCouple.D a b) (v : PLift (d = c)),
          zmod3ExactCouple.dCast ha hb f v = f ⟨by have := v.down; omega⟩ := by
        rintro _ _ _ _ rfl rfl _ _; rfl
      exact hdcast (a := 1 + (r + 1 : ℕ)) (b := 1 + (r + 1 : ℕ))
        (c := 1 + (r : ℤ) + 1) (d := 1 + (r : ℤ) + 1) (by omega) (by omega)
        (c1Fun (r + 1)) ⟨by have := u.down; omega⟩
    have heq : (⟨c1Fun, hc1_mem⟩ : (stemTower zmod3ExactCouple 1 1).lim) = 0 := Subsingleton.elim _ _
    have h0 := congrFun (congrFun (congrArg Subtype.val heq) 0) ⟨rfl⟩
    exact (by decide : (1 : ZMod 3) ≠ 0) h0
  refine ⟨hHP, h2, hlim_ne,
    fun n s => filtrationToEInfty_bijective_of_twoTorsion zmod3ExactCouple hHP h2 n s
      fun y _ => hall_odd _ _ y,
    fun x => ⟨fun _ => hall_odd 0 0 x, fun hx s => oddTorsion_mem_filtration zmod3ExactCouple h2 0 hx s⟩⟩

/-- Sanity check for `isOddTorsion_iff_forall_two_pow_dvd` on `ℤ × ZMod 3` (finitely generated,
containing both torsion-free `ℤ` and odd torsion `ZMod 3`). -/
theorem int_prod_zmod3_two_pow_dvd_sanity :
    ¬ IsOddTorsion ((1, 0) : ℤ × ZMod 3) ∧
    IsOddTorsion ((0, 1) : ℤ × ZMod 3) ∧
    (∀ x : ℤ × ZMod 3, (∀ r : ℕ, ∃ y : ℤ × ZMod 3, (2 ^ r : ℤ) • y = x) ↔ IsOddTorsion x) :=
  ⟨fun ⟨m, hm, h⟩ => by
    have h1 : (m : ℤ) * 1 = 0 := by simpa using congrArg Prod.fst h
    have hm0 : m = 0 := by omega
    rw [hm0] at hm; exact Nat.not_odd_zero hm,
   ⟨3, ⟨1, rfl⟩, Prod.ext rfl (by decide)⟩,
   isOddTorsion_iff_forall_two_pow_dvd⟩

end Witnesses

end SymmetryPhysics.Topology.GeometricBordism.AdamsTwoTorsion
