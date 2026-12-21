/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.TQFT.MTC.SUNLevelOneGaussSum
import EverythingIsALie.TQFT.MTC.EvenOrderAbelianTQFT
import EverythingIsALie.TQFT.MTC.SU2LevelKMTC

/-!
# `SU(N)_1` Gapped Boundaries, Fermionic Spin Dichotomy, & Hsin–Seiberg Level–Rank Duality

Completes the all-rank (`N ≥ 1` / `N ≥ 2`) analysis of `SU(N)_1` Chern–Simons modular tensor
categories, building on `SUNLevelOneGaussSum.lean`:
1. **Exact All-`N` Bosonic Gapped Boundary Classification:** Defines bosonic Lagrangian subgroups
   of `SU(N)_1` (`Nat.card L * Nat.card L = N` and `∀ a ∈ L, sunOneTheta N a = 1`), proves
   automatic mutual locality, uniqueness of the order-`m` subgroup in `ZMod (m²)`, and the exact
   classification theorem:
   `SU(N)_1` admits a bosonic Lagrangian subgroup IF AND ONLY IF `∃ m : ℕ, Odd m ∧ N = m ^ 2`.
2. **Even-Square Fermionic Dichotomy & Chiral Obstruction:** For every even square `N = (2r)²`
   (`r ≥ 1`), the unique order-`2r` isotropic subgroup `L = (2r) • ZMod (4r²)` has a fermionic
   generator `sunOneTheta (4r²) (2r) = -1` and `c_- = 4r² - 1 ≡ 3 (mod 4)`. Proves
   `sunOneChiralPhase N = 1 ↔ 8 ∣ (N - 1)`, with concrete witnesses at `N = 2, 3, 4, 9` (the
   minimal nontrivial bosonic boundary `{0, 3, 6}`) and `N = 17` (`τ = 1`, yet no bosonic boundary).
3. **Exact All-`N` Hsin–Seiberg Level–Rank Duality `SU(N)_1 ↔ U(1)_{-N}`:**
   - **Odd `N ≥ 1`:** Exact on-the-nose bosonic identity `sunOneTheta N a = tqftHalfSpin N (-1) a`,
     identifying `SU(N)_1` with the minimal Abelian MTC `𝒜^{N, -1}`.
   - **Even `N ≥ 2`:** Exact spin-TQFT braided equivalence `SU(N)_1 ⊠ sVec ≃ 𝒜^{N, -1} ⊠ sVec`
     via the additive automorphism `(a, ε) ↦ (a, ε + a mod 2)`, together with the sharp obstruction
     without `⊠ sVec`: `τ(SU(N)_1) / τ(𝒜^{N, -1}) = exp(2π i N / 8)`, forbidding any bosonic
     spin-preserving bijection whenever `¬ (8 ∣ N)` (and explicitly at `N = 2`, Semion vs.
     anti-Semion).
   - **Exact `SU(2)_1` Cross-Check:** Agrees identically with `SU(2)_k` at `k = 1` from
     `SU2LevelKMTC.lean`.
-/

namespace EverythingIsALie.TQFT.SUNLevelOne
open EverythingIsALie.GeneralizedSymmetries

open scoped Matrix BigOperators
open EverythingIsALie.Gauge EverythingIsALie.TQFT.AbelianTQFT
open EverythingIsALie.TQFT.EvenAbelianTQFT EverythingIsALie.TQFT.SU2LevelK

/-! ### 1. Exact All-`N` Classification of Bosonic Gapped Boundaries (Lagrangian Subgroups) -/

/-- A bosonic Lagrangian subgroup of `SU(N)_1`: maximal order `|L|² = N` consisting solely of
bosons (`θ_a = 1`). Mutual locality `B(a, b) = 1` follows automatically from the ribbon identity. -/
def IsBosonicLagrangianSUNOne (N : ℕ) (L : AddSubgroup (ZMod N)) : Prop :=
  Nat.card L * Nat.card L = N ∧ ∀ a ∈ L, sunOneTheta N a = 1

/-- Automatic mutual locality: every bosonic Lagrangian subgroup of `SU(N)_1` is isotropic. -/
theorem isBosonicLagrangianSUNOne_isotropic {N : ℕ} (hN : 1 ≤ N) {L : AddSubgroup (ZMod N)}
    (hL : IsBosonicLagrangianSUNOne N L) :
    ∀ a ∈ L, ∀ b ∈ L, tqftBraiding N (-1) a b = 1 := by
  intro a ha b hb
  have hrib := sunOneTheta_add hN a b
  rw [hL.2 (a + b) (L.add_mem ha hb), hL.2 a ha, hL.2 b hb, one_mul, one_mul] at hrib
  exact hrib.symm

/-- Canonical order-`m` subgroup `m • ZMod (m²)` inside `ZMod (m²)`. -/
def sqrtSubgroup (m : ℕ) : AddSubgroup (ZMod (m ^ 2)) :=
  AddSubgroup.zmultiples ((m : ℕ) : ZMod (m ^ 2))

theorem sqrtSubgroup_card {m : ℕ} (hm : 1 ≤ m) : Nat.card (sqrtSubgroup m) = m := by
  have : NeZero (m ^ 2) := ⟨by positivity⟩
  have hmem : ∀ k : Fin m, ((k.1 * m : ℕ) : ZMod (m ^ 2)) ∈ sqrtSubgroup m := fun k => by
    refine ⟨(k.1 : ℤ), ?_⟩
    simp [zsmul_eq_mul]
  let f : Fin m → sqrtSubgroup m := fun k => ⟨((k.1 * m : ℕ) : ZMod (m ^ 2)), hmem k⟩
  have hinj : Function.Injective f := by
    intro k₁ k₂ h
    have hval := congrArg (fun x : sqrtSubgroup m => x.1.val) h
    dsimp only [f] at hval
    have hlt₁ : k₁.1 * m < m ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right k₁.2 (by omega)
    have hlt₂ : k₂.1 * m < m ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right k₂.2 (by omega)
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hval)
  have hsurj : Function.Surjective f := by
    rintro ⟨a, z, rfl⟩
    let k : ℕ := (z % (m : ℤ)).toNat
    have hk_nonneg : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (by omega)
    have hk_lt : k < m := by
      have hlt := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < m); omega
    refine ⟨⟨k, hk_lt⟩, Subtype.ext ?_⟩
    dsimp only [f]
    let q : ℤ := z / (m : ℤ)
    have hdiv : z = (k : ℤ) + (m : ℤ) * q := by
      have h1 := Int.mul_ediv_add_emod z (m : ℤ)
      have h2 : (k : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg hk_nonneg
      linarith
    have hmul : z * (m : ℤ) = ((k * m : ℕ) : ℤ) + ((m ^ 2 : ℕ) : ℤ) * q := by
      rw [hdiv]; push_cast; ring
    have hcast := congrArg (Int.cast : ℤ → ZMod (m ^ 2)) hmul
    simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] at hcast
    simpa [zsmul_eq_mul] using hcast.symm
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card, Fintype.card_fin]

theorem sqrtSubgroup_isotropic {m : ℕ} :
    ∀ a ∈ sqrtSubgroup m, ∀ b ∈ sqrtSubgroup m, tqftBraiding (m ^ 2) (-1) a b = 1 := by
  rintro a ⟨z₁, rfl⟩ b ⟨z₂, rfl⟩
  unfold tqftBraiding
  have hzero : ((-1 : ℤ) : ZMod (m ^ 2)) * (z₁ • ((m : ℕ) : ZMod (m ^ 2))) *
      (z₂ • ((m : ℕ) : ZMod (m ^ 2))) = 0 := by
    simp only [zsmul_eq_mul]
    calc _ = (-1 : ZMod (m ^ 2)) * (z₁ : ZMod (m ^ 2)) * (z₂ : ZMod (m ^ 2)) *
              (((m ^ 2 : ℕ) : ZMod (m ^ 2))) := by push_cast; ring
      _ = 0 := by rw [ZMod.natCast_self, mul_zero]
  rw [hzero]; simp [zmodPhase]

/-- **Uniqueness of the Order-`m` Subgroup in `ZMod (m²)`:** Every subgroup `L ≤ ZMod (m²)` of
cardinality `m` equals `sqrtSubgroup m = m • ZMod (m²)`. -/
theorem unique_order_sqrt_subgroup {m : ℕ} (hm : 1 ≤ m) {L : AddSubgroup (ZMod (m ^ 2))}
    (hcard : Nat.card L = m) : L = sqrtSubgroup m := by
  have : NeZero (m ^ 2) := ⟨by positivity⟩
  have hmul := AddSubgroup.card_mul_index L
  rw [hcard, Nat.card_eq_fintype_card, ZMod.card] at hmul
  have hidx : L.index = m := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by simpa [sq] using hmul)
  have hgen : ((m : ℕ) : ZMod (m ^ 2)) ∈ L := by
    have hq : m • (QuotientAddGroup.mk (1 : ZMod (m ^ 2)) : ZMod (m ^ 2) ⧸ L) = 0 := by
      have hdvd : addOrderOf (QuotientAddGroup.mk (1 : ZMod (m ^ 2)) : ZMod (m ^ 2) ⧸ L) ∣
          Nat.card (ZMod (m ^ 2) ⧸ L) := addOrderOf_dvd_natCard _
      rw [show Nat.card (ZMod (m ^ 2) ⧸ L) = L.index from rfl, hidx] at hdvd
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq
    simpa [nsmul_eq_mul] using hq
  have hle : sqrtSubgroup m ≤ L := by
    unfold sqrtSubgroup; rwa [AddSubgroup.zmultiples_le]
  classical
  have hfin : Fintype.card (sqrtSubgroup m) = Fintype.card L := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, sqrtSubgroup_card hm, hcard]
  have hset : (sqrtSubgroup m : Set (ZMod (m ^ 2))) = (L : Set (ZMod (m ^ 2))) :=
    Set.eq_of_subset_of_card_le hle (le_of_eq hfin.symm)
  exact (SetLike.ext'_iff.mpr hset).symm

/-- Spin of the canonical generator `m ∈ ZMod (m²)` in `SU(m²)_1`: `θ(m) = (-1)^(m - 1)`. -/
theorem sunOneTheta_sqrt_generator {m : ℕ} (hm : 1 ≤ m) :
    sunOneTheta (m ^ 2) ((m : ℕ) : ZMod (m ^ 2)) = (-1 : ℂ) ^ (m - 1) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((m : ℕ) : ZMod (m ^ 2)) = ((m : ℤ) : ZMod (m ^ 2)) := by simp
  rw [hcast, sunOneTheta_intCast (by nlinarith : 1 ≤ m ^ 2)]
  have harg : Real.pi * Complex.I * ((((m : ℤ) : ℂ)) * (((m ^ 2 : ℕ) : ℂ) - (((m : ℤ) : ℂ)))) /
        ((m ^ 2 : ℕ) : ℂ) =
      ((m - 1 : ℕ) : ℂ) * (Real.pi * Complex.I) := by
    rw [Nat.cast_sub hm]; push_cast; field_simp [hm0]
  rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

theorem sunOneTheta_sqrtSubgroup_odd {m : ℕ} (hodd : Odd m) {a : ZMod (m ^ 2)}
    (ha : a ∈ sqrtSubgroup m) : sunOneTheta (m ^ 2) a = 1 := by
  rcases hodd with ⟨t, rfl⟩
  have hm : 1 ≤ 2 * t + 1 := by omega
  have hm0 : ((2 * t + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases ha with ⟨z, rfl⟩
  dsimp only
  have hcast : z • ((2 * t + 1 : ℕ) : ZMod ((2 * t + 1) ^ 2)) =
      ((z * ((2 * t + 1 : ℕ) : ℤ) : ℤ) : ZMod ((2 * t + 1) ^ 2)) := by
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  rw [hcast, sunOneTheta_intCast (by nlinarith : 1 ≤ (2 * t + 1) ^ 2)]
  have heven : ∃ c : ℤ, z * (((2 * t + 1 : ℕ) : ℤ) - z) = 2 * c := by
    rcases Int.even_or_odd z with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact ⟨s * (((2 * t + 1 : ℕ) : ℤ) - (s + s)), by ring⟩
    · exact ⟨(2 * s + 1) * ((t : ℤ) - s), by push_cast; ring⟩
  rcases heven with ⟨c, hc⟩
  have hint : (z * ((2 * t + 1 : ℕ) : ℤ)) * ((((2 * t + 1) ^ 2 : ℕ) : ℤ) - z * ((2 * t + 1 : ℕ) : ℤ)) =
      2 * c * (((2 * t + 1) ^ 2 : ℕ) : ℤ) := by
    push_cast at hc ⊢; linear_combination ((2 * (t : ℤ) + 1) ^ 2) * hc
  have hintC : (((z * ((2 * t + 1 : ℕ) : ℤ) : ℤ) : ℂ)) *
        ((((2 * t + 1) ^ 2 : ℕ) : ℂ) - (((z * ((2 * t + 1 : ℕ) : ℤ) : ℤ) : ℂ))) =
      2 * (c : ℂ) * (((2 * t + 1) ^ 2 : ℕ) : ℂ) := by exact_mod_cast hint
  have harg : Real.pi * Complex.I *
        ((((z * ((2 * t + 1 : ℕ) : ℤ) : ℤ) : ℂ)) *
          ((((2 * t + 1) ^ 2 : ℕ) : ℂ) - (((z * ((2 * t + 1 : ℕ) : ℤ) : ℤ) : ℂ)))) /
        (((2 * t + 1) ^ 2 : ℕ) : ℂ) =
      (c : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hintC]; have hm20 : (((2 * t + 1) ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by nlinarith : (2 * t + 1) ^ 2 ≠ 0)
    field_simp [hm20]
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

/-- **Exact All-`N` Bosonic Gapped Boundary Classification for `SU(N)_1`:**
For every `N ≥ 1`, `SU(N)_1` admits a bosonic Lagrangian subgroup IF AND ONLY IF `N` is the
square of an odd integer (`∃ m, Odd m ∧ N = m ^ 2`). -/
theorem sunOne_bosonic_lagrangian_iff {N : ℕ} (hN : 1 ≤ N) :
    (∃ L : AddSubgroup (ZMod N), IsBosonicLagrangianSUNOne N L) ↔
      ∃ m : ℕ, Odd m ∧ N = m ^ 2 := by
  constructor
  · rintro ⟨L, hcard_sq, hbos⟩
    obtain ⟨m, hm_card⟩ : ∃ m : ℕ, Nat.card L = m := ⟨Nat.card L, rfl⟩
    have hN_eq : N = m ^ 2 := by rw [sq, ← hm_card]; exact hcard_sq.symm
    subst hN_eq
    have hm : 1 ≤ m := by nlinarith
    have hL_eq : L = sqrtSubgroup m := unique_order_sqrt_subgroup hm hm_card
    have hgen_mem : ((m : ℕ) : ZMod (m ^ 2)) ∈ L := by
      rw [hL_eq]; exact ⟨1, by simp⟩
    have hth1 : (-1 : ℂ) ^ (m - 1) = 1 := by
      rw [← sunOneTheta_sqrt_generator hm]; exact hbos _ hgen_mem
    refine ⟨m, ?_, rfl⟩
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | hodd
    · exfalso
      have hr : 1 ≤ r := by omega
      have hodd_sub : Odd (r + r - 1) := ⟨r - 1, by omega⟩
      rw [hodd_sub.neg_one_pow] at hth1
      norm_num at hth1
    · exact hodd
  · rintro ⟨m, hodd, rfl⟩
    have hm : 1 ≤ m := by rcases hodd with ⟨t, rfl⟩; omega
    refine ⟨sqrtSubgroup m, ?_, fun a ha => sunOneTheta_sqrtSubgroup_odd hodd ha⟩
    rw [sqrtSubgroup_card hm, sq]

/-! ### 2. Chiral Central Charge Obstruction, Even-Square Fermionic Dichotomy, & Witnesses -/

/-- **Exact Chiral Central Charge Vanishing Criterion:**
`τ(SU(N)_1) = 1 ↔ 8 ∣ (N - 1)` for every `N ≥ 1`. -/
theorem sunOneChiralPhase_eq_one_iff {N : ℕ} [NeZero N] :
    sunOneChiralPhase N = 1 ↔ 8 ∣ (N - 1) := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  rw [sunOneChiralPhase_eq, Complex.exp_eq_one_iff]
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨k, hk⟩
    have hmul : (2 * Real.pi * Complex.I : ℂ) * ((((N : ℤ) - 1 : ℤ) : ℂ) / 8) =
        (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by linear_combination hk
    have hdiv : (((N : ℤ) - 1 : ℤ) : ℂ) / 8 = (k : ℂ) := mul_left_cancel₀ h2piI hmul
    have hintC : (((N : ℤ) - 1 : ℤ) : ℂ) = ((8 * k : ℤ) : ℂ) := by
      rw [Int.cast_mul, Int.cast_ofNat]; linear_combination 8 * hdiv
    have hint : (N : ℤ) - 1 = 8 * k := by exact_mod_cast hintC
    have hk0 : 0 ≤ k := by omega
    exact ⟨k.toNat, by omega⟩
  · rintro ⟨q, hq⟩
    refine ⟨(q : ℤ), ?_⟩
    have hint : (N : ℤ) - 1 = 8 * (q : ℤ) := by omega
    have hintC : (((N : ℤ) - 1 : ℤ) : ℂ) = 8 * (q : ℂ) := by exact_mod_cast hint
    rw [hintC]; push_cast; ring

theorem sunOneChiralPhase_ne_one_of_not_dvd {N : ℕ} [NeZero N] (h : ¬ (8 ∣ (N - 1))) :
    sunOneChiralPhase N ≠ 1 := fun h1 => h (sunOneChiralPhase_eq_one_iff.mp h1)

/-- **Fermionic (Spin) Boundary Dichotomy for Even Squares `N = (2r)²` (`r ≥ 1`):**
The unique order-`2r` subgroup `L = (2r) • ZMod (4r²)` is isotropic, yet its generator `2r` is a
fermion (`θ(2r) = -1`), matching `c_- = 4r² - 1 ≡ 3 (mod 4) ≢ 0 (mod 8)` and ruling out any
bosonic Lagrangian subgroup. -/
theorem sunOne_even_square_fermionic_dichotomy {r : ℕ} (hr : 1 ≤ r) :
    let N := (2 * r) ^ 2
    have : NeZero N := ⟨by positivity⟩
    Nat.card (sqrtSubgroup (2 * r)) * Nat.card (sqrtSubgroup (2 * r)) = N ∧
    (∀ a ∈ sqrtSubgroup (2 * r), ∀ b ∈ sqrtSubgroup (2 * r), tqftBraiding N (-1) a b = 1) ∧
    (∀ L : AddSubgroup (ZMod N), Nat.card L * Nat.card L = N → L = sqrtSubgroup (2 * r)) ∧
    sunOneTheta N ((2 * r : ℕ) : ZMod N) = -1 ∧
    ((N - 1) % 4 = 3 ∧ ¬ (8 ∣ (N - 1)) ∧ sunOneChiralPhase N ≠ 1) ∧
    ¬ ∃ L : AddSubgroup (ZMod N), IsBosonicLagrangianSUNOne N L := by
  intro N
  have : NeZero N := ⟨by positivity⟩
  have h2r : 1 ≤ 2 * r := by omega
  have hcard : Nat.card (sqrtSubgroup (2 * r)) = 2 * r := sqrtSubgroup_card h2r
  have hferm : sunOneTheta N ((2 * r : ℕ) : ZMod N) = -1 := by
    rw [sunOneTheta_sqrt_generator h2r]
    have hodd_sub : Odd (2 * r - 1) := ⟨r - 1, by omega⟩
    exact hodd_sub.neg_one_pow
  have hmod4 : (N - 1) % 4 = 3 := by
    have h4 : N = 4 * r ^ 2 := by dsimp only [N]; ring
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    omega
  have hndvd8 : ¬ (8 ∣ (N - 1)) := by omega
  have hnobos : ¬ ∃ L : AddSubgroup (ZMod N), IsBosonicLagrangianSUNOne N L := by
    rw [sunOne_bosonic_lagrangian_iff (by dsimp only [N]; nlinarith : 1 ≤ N)]
    rintro ⟨m, hodd, hm⟩
    have heq : m = 2 * r := by dsimp only [N] at hm; nlinarith
    rw [heq] at hodd
    exact (Nat.not_odd_iff_even.mpr ⟨r, by omega⟩) hodd
  exact ⟨by dsimp only [N]; rw [hcard, sq], sqrtSubgroup_isotropic,
    fun L hL => unique_order_sqrt_subgroup h2r (by dsimp only [N] at hL; nlinarith),
    hferm, ⟨hmod4, hndvd8, sunOneChiralPhase_ne_one_of_not_dvd hndvd8⟩, hnobos⟩

/-- **Concrete Boundary Witnesses (`N = 2, 3, 4, 9, 17`):**
- `N = 2` (Semion, `c_- = 1`), `N = 3` (`c_- = 2`), `N = 4` (`c_- = 3`, fermionic order-2
  isotropic subgroup `{0, 2}` with `θ(2) = -1`): no bosonic Lagrangian subgroup.
- `N = 9` (`c_- = 8 ≡ 0 mod 8`): FIRST nontrivial `SU(N)_1` with a bosonic Lagrangian subgroup
  `L = {0, 3, 6}` (none exists for `2 ≤ N < 9`).
- `N = 17` (`c_- = 16 ≡ 0 mod 8`, `τ = 1`): vanishing chiral central charge mod 8 is necessary
  but NOT sufficient — `SU(17)_1` still has no bosonic Lagrangian subgroup. -/
theorem sunOne_boundary_witnesses :
    (sunOneChiralPhase 2 ≠ 1 ∧ ¬ ∃ L : AddSubgroup (ZMod 2), IsBosonicLagrangianSUNOne 2 L) ∧
    (sunOneChiralPhase 3 ≠ 1 ∧ ¬ ∃ L : AddSubgroup (ZMod 3), IsBosonicLagrangianSUNOne 3 L) ∧
    (sunOneTheta 4 (2 : ZMod 4) = -1 ∧ sunOneChiralPhase 4 ≠ 1 ∧
      ¬ ∃ L : AddSubgroup (ZMod 4), IsBosonicLagrangianSUNOne 4 L) ∧
    (sunOneChiralPhase 9 = 1 ∧ IsBosonicLagrangianSUNOne 9 (sqrtSubgroup 3) ∧
      (∀ a : ZMod 9, a ∈ sqrtSubgroup 3 ↔ a = 0 ∨ a = 3 ∨ a = 6) ∧
      (∀ N : ℕ, 2 ≤ N → N < 9 → ¬ ∃ L : AddSubgroup (ZMod N), IsBosonicLagrangianSUNOne N L)) ∧
    (sunOneChiralPhase 17 = 1 ∧ ¬ ∃ L : AddSubgroup (ZMod 17), IsBosonicLagrangianSUNOne 17 L) := by
  have h4 := sunOne_even_square_fermionic_dichotomy (r := 1) (by omega)
  have h9L : IsBosonicLagrangianSUNOne 9 (sqrtSubgroup 3) :=
    ⟨by change Nat.card (sqrtSubgroup 3) * Nat.card (sqrtSubgroup 3) = 3 ^ 2
        rw [sqrtSubgroup_card (by omega), sq],
     fun a ha => sunOneTheta_sqrtSubgroup_odd ⟨1, rfl⟩ ha⟩
  have h9mem : ∀ a : ZMod 9, a ∈ sqrtSubgroup 3 ↔ a = 0 ∨ a = 3 ∨ a = 6 := by
    intro a; constructor
    · rintro ⟨z, rfl⟩; dsimp only
      have hdiv : z = 3 * (z / 3) + z % 3 := (Int.mul_ediv_add_emod z 3).symm
      have hmul : z • ((3 : ℕ) : ZMod 9) = ((z % 3 : ℤ) : ZMod 9) * (3 : ZMod 9) := by
        simp only [zsmul_eq_mul, Nat.cast_ofNat]
        calc (z : ZMod 9) * 3 = ((3 * (z / 3) + z % 3 : ℤ) : ZMod 9) * 3 := by rw [← hdiv]
          _ = (((z / 3 : ℤ) : ZMod 9) * (9 : ZMod 9)) + ((z % 3 : ℤ) : ZMod 9) * 3 := by push_cast; ring
          _ = ((z % 3 : ℤ) : ZMod 9) * 3 := by rw [show (9 : ZMod 9) = 0 by decide, mul_zero, zero_add]
      rw [hmul]
      rcases (by omega : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2) with h | h | h <;> rw [h]
      · left; decide
      · right; left; decide
      · right; right; decide
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
  have hmin9 : ∀ N : ℕ, 2 ≤ N → N < 9 → ¬ ∃ L : AddSubgroup (ZMod N), IsBosonicLagrangianSUNOne N L := by
    intro N hN2 hN9; rw [sunOne_bosonic_lagrangian_iff (by omega)]; rintro ⟨m, hodd, rfl⟩
    have hm2 : m = 2 := by nlinarith
    subst hm2; exact (Nat.not_odd_iff_even.mpr ⟨1, rfl⟩) hodd
  have h17 : ¬ ∃ L : AddSubgroup (ZMod 17), IsBosonicLagrangianSUNOne 17 L := by
    rw [sunOne_bosonic_lagrangian_iff (by omega)]; rintro ⟨m, _, hm⟩
    have : m ≤ 4 := by nlinarith
    interval_cases m <;> omega
  exact ⟨⟨sunOneChiralPhase_ne_one_of_not_dvd (by decide), hmin9 2 (by omega) (by omega)⟩,
    ⟨sunOneChiralPhase_ne_one_of_not_dvd (by decide), hmin9 3 (by omega) (by omega)⟩,
    ⟨by simpa using h4.2.2.2.1, sunOneChiralPhase_ne_one_of_not_dvd (by decide), by simpa using h4.2.2.2.2.2⟩,
    ⟨sunOneChiralPhase_eq_one_iff.mpr (by decide), h9L, h9mem, hmin9⟩,
    ⟨sunOneChiralPhase_eq_one_iff.mpr (by decide), h17⟩⟩

/-! ### 3. Exact All-`N` Hsin–Seiberg Level–Rank Duality `SU(N)_1 ↔ U(1)_{-N}` -/

/-- **Odd-`N` Bosonic Level–Rank Duality (`SU(N)_1 = 𝒜^{N, -1}`):**
For every odd `N ≥ 1` and every `a : ZMod N`, `sunOneTheta N a = tqftHalfSpin N (-1) a`
identically on the nose (matching spins, braiding `tqftBraiding N (-1)`, `S`, `T`, and Gauss sum). -/
theorem sunOneTheta_eq_tqftHalfSpin_of_odd {N : ℕ} (hN : 1 ≤ N) (hodd : Odd N) (a : ZMod N) :
    sunOneTheta N a = tqftHalfSpin N (-1) a := by
  have : NeZero N := ⟨by omega⟩
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases hodd with ⟨K, rfl⟩
  have hcast_arg : ((-1 : ℤ) : ZMod (2 * K + 1)) * invTwo (2 * K + 1) * a * a =
      ((-((K + 1 : ℕ) : ℤ) * (a.val : ℤ) * (a.val : ℤ) : ℤ) : ZMod (2 * K + 1)) := by
    unfold invTwo; rw [show (2 * K + 1 + 1) / 2 = K + 1 by omega]; simp [mul_assoc]
  unfold tqftHalfSpin; rw [hcast_arg]
  have hzphase : zmodPhase (2 * K + 1)
        (((-((K + 1 : ℕ) : ℤ) * (a.val : ℤ) * (a.val : ℤ) : ℤ) : ZMod (2 * K + 1))) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((((-((K + 1 : ℕ) : ℤ) * (a.val : ℤ) * (a.val : ℤ) : ℤ) : ℂ)) / ((2 * K + 1 : ℕ) : ℂ))) := by
    set z : ℤ := -((K + 1 : ℕ) : ℤ) * (a.val : ℤ) * (a.val : ℤ); set u : ℕ := (z : ZMod (2 * K + 1)).val
    rcases (by rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp [u] : ((2 * K + 1 : ℕ) : ℤ) ∣ (z - (u : ℤ))) with ⟨q, hq⟩
    have hqC : (z : ℂ) = (u : ℂ) + ((2 * K + 1 : ℕ) : ℂ) * (q : ℂ) := by exact_mod_cast (by linarith : z = (u : ℤ) + ((2 * K + 1 : ℕ) : ℤ) * q)
    have hdiff : 2 * Real.pi * Complex.I * ((z : ℂ) / ((2 * K + 1 : ℕ) : ℂ)) =
        2 * Real.pi * Complex.I * ((u : ℂ) / ((2 * K + 1 : ℕ) : ℂ)) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hqC]; field_simp [hN0]
    unfold zmodPhase; rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hzphase]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (a.val : ℤ) * ((a.val : ℤ) + 1) = 2 * m := by
    rcases Nat.even_or_odd a.val with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact ⟨(s : ℤ) * ((a.val : ℤ) + 1), by rw [hs]; push_cast; ring⟩
    · exact ⟨(a.val : ℤ) * ((s : ℤ) + 1), by rw [hs]; push_cast; ring⟩
  have hint : (a.val : ℤ) * (((2 * K + 1 : ℕ) : ℤ) - (a.val : ℤ)) =
      2 * (-((K + 1 : ℕ) : ℤ) * (a.val : ℤ) * (a.val : ℤ)) + 2 * m * ((2 * K + 1 : ℕ) : ℤ) := by
    push_cast at hm ⊢; linear_combination (2 * (K : ℤ) + 1) * hm
  have hintC : (a.val : ℂ) * (((2 * K + 1 : ℕ) : ℂ) - (a.val : ℂ)) =
      2 * (((-((K + 1 : ℕ) : ℤ) * (a.val : ℤ) * (a.val : ℤ) : ℤ) : ℂ)) +
      2 * (m : ℂ) * ((2 * K + 1 : ℕ) : ℂ) := by exact_mod_cast hint
  unfold sunOneTheta
  rw [show Real.pi * Complex.I * ((a.val : ℂ) * (((2 * K + 1 : ℕ) : ℂ) - (a.val : ℂ))) / ((2 * K + 1 : ℕ) : ℂ) =
      2 * Real.pi * Complex.I * ((((-((K + 1 : ℕ) : ℤ) * (a.val : ℤ) * (a.val : ℤ) : ℤ) : ℂ)) / ((2 * K + 1 : ℕ) : ℂ)) +
      (m : ℂ) * (2 * Real.pi * Complex.I) by rw [hintC]; field_simp [hN0],
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem sunOneGaussSum_eq_gaussSum_of_odd {N : ℕ} [NeZero N] (hodd : Odd N) :
    sunOneGaussSum N = gaussSum N (-1) :=
  Finset.sum_congr rfl fun a _ =>
    sunOneTheta_eq_tqftHalfSpin_of_odd (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)) hodd a

/-- Super-modular category `sVec` topological spin on `ZMod 2`: `sVecSpin 0 = 1`, `sVecSpin 1 = -1`. -/
def sVecSpin (ε : ZMod 2) : ℂ := (-1 : ℂ) ^ ε.val

theorem sVecSpin_add (ε η : ZMod 2) : sVecSpin (ε + η) = sVecSpin ε * sVecSpin η := by
  rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) ε with rfl | rfl <;>
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) η with rfl | rfl <;>
    simp [sVecSpin]
  rw [show (1 : ZMod 2) + 1 = 0 by decide]; simp [ZMod.val_one]

theorem sVecSpin_natCast (n : ℕ) : sVecSpin (n : ZMod 2) = (-1 : ℂ) ^ n := by
  induction n with
  | zero => simp [sVecSpin]
  | succ k ih =>
    rw [Nat.cast_succ, sVecSpin_add, ih, pow_succ]
    simp [sVecSpin, ZMod.val_one]

/-- Topological spin on the super-modular Deligne product `MTC ⊠ sVec` over `ZMod N × ZMod 2`. -/
def spinProductTheta {N : ℕ} (θ : ZMod N → ℂ) (x : ZMod N × ZMod 2) : ℂ :=
  θ x.1 * sVecSpin x.2

/-- Mutual braiding on `MTC ⊠ sVec` (the transparent fermion `ψ ∈ sVec` braids trivially). -/
def spinProductBraiding {N : ℕ} (B : ZMod N → ZMod N → ℂ) (x y : ZMod N × ZMod 2) : ℂ :=
  B x.1 y.1

/-- Canonical parity homomorphism `ZMod N →+ ZMod 2` for even `N`. -/
def zmodParity {N : ℕ} (heven : Even N) : ZMod N →+ ZMod 2 :=
  (ZMod.castHom (show 2 ∣ N by rcases heven with ⟨k, rfl⟩; exact ⟨k, by omega⟩) (ZMod 2)).toAddMonoidHom

theorem zmodParity_apply {N : ℕ} [NeZero N] (heven : Even N) (a : ZMod N) :
    zmodParity heven a = (a.val : ZMod 2) := by
  unfold zmodParity
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  simp

/-- Explicit additive automorphism `Φ(a, ε) = (a, ε + a mod 2)` of `ZMod N × ZMod 2` realizing
the Hsin–Seiberg spin-TQFT level–rank duality `SU(N)_1 ⊠ sVec ≃ 𝒜^{N, -1} ⊠ sVec` for even `N`. -/
def levelRankSpinEquiv {N : ℕ} (heven : Even N) : (ZMod N × ZMod 2) ≃+ (ZMod N × ZMod 2) where
  toFun x := (x.1, x.2 + zmodParity heven x.1)
  invFun x := (x.1, x.2 - zmodParity heven x.1)
  left_inv x := by apply Prod.ext <;> simp
  right_inv x := by apply Prod.ext <;> simp
  map_add' x y := by apply Prod.ext <;> simp [map_add]; ring

/-- **Even-`N` Spin-TQFT Level–Rank Duality (`SU(N)_1 ⊠ sVec ≃ 𝒜^{N, -1} ⊠ sVec`):**
For every even `N ≥ 2`, `levelRankSpinEquiv` preserves both topological spin and mutual braiding
identically on the nose. -/
theorem levelRankSpinEquiv_preserves_spin {N : ℕ} (hN : 2 ≤ N) (heven : Even N)
    (x : ZMod N × ZMod 2) :
    spinProductTheta (evenTheta N (-1)) (levelRankSpinEquiv heven x) =
      spinProductTheta (sunOneTheta N) x := by
  have : NeZero N := ⟨by omega⟩
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases x with ⟨a, ε⟩
  unfold spinProductTheta levelRankSpinEquiv
  dsimp only [AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [sVecSpin_add, zmodParity_apply heven, sVecSpin_natCast]
  have hspin : sunOneTheta N a = evenTheta N (-1) a * (-1 : ℂ) ^ a.val := by
    unfold sunOneTheta evenTheta
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; field_simp [hN0]; ring
  rw [hspin]; ring

theorem levelRankSpinEquiv_preserves_braiding {N : ℕ} (heven : Even N) (x y : ZMod N × ZMod 2) :
    spinProductBraiding (tqftBraiding N (-1)) (levelRankSpinEquiv heven x) (levelRankSpinEquiv heven y) =
      spinProductBraiding (tqftBraiding N (-1)) x y := rfl

/-- Exact Gauss sum of bosonic `𝒜^{N, -1}` (`U(1)_{-N}`) for every even `N ≥ 2`:
`G^{even}(N, -1) = √N · exp(-π i / 4)` and `τ(𝒜^{N, -1}) = exp(-π i / 4)`. -/
theorem evenGaussSum_neg_one {N : ℕ} [NeZero N] (heven : Even N) :
    evenGaussSum N (-1) =
      (Real.sqrt (N : ℝ) : ℂ) * Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) ∧
    evenChiralCentralPhase N (-1) = Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) := by
  have hN2 : 2 ≤ N := by rcases heven with ⟨k, rfl⟩; have := NeZero.ne (k + k); omega
  have hsum : evenGaussSum N (-1) =
      star (∑ r ∈ Finset.range N, Complex.exp (Real.pi * Complex.I * (r : ℂ) ^ 2 / (N : ℂ))) := by
    unfold evenGaussSum
    have hbij : ∑ a : ZMod N, evenTheta N (-1) a =
        ∑ r ∈ Finset.range N, Complex.exp (-Real.pi * Complex.I * (r : ℂ) ^ 2 / (N : ℂ)) :=
      Finset.sum_bij (fun a _ => a.val) (fun a _ => Finset.mem_range.mpr (ZMod.val_lt a))
        (fun a₁ _ a₂ _ h => ZMod.val_injective N h)
        (fun r hr => ⟨(r : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩)
        (fun a _ => by unfold evenTheta; congr 1; push_cast; ring)
    rw [hbij, star_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, map_natCast]; ring
  have hG : evenGaussSum N (-1) =
      (Real.sqrt (N : ℝ) : ℂ) * Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) := by
    rw [hsum, even_quadratic_gauss_sum hN2 heven, Complex.star_def, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 2; ring
  have hsqrt0 : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))).ne'
  exact ⟨hG, by unfold evenChiralCentralPhase; rw [hG, mul_div_cancel_left₀ _ hsqrt0]⟩

/-- **Exact Chiral Central Charge Phase Ratio & No-Bosonic-Equivalence Obstruction (Even `N`):**
For every even `N ≥ 2`:
- `τ(SU(N)_1) / τ(𝒜^{N, -1}) = exp(2π i N / 8)`,
- `τ(SU(N)_1) = τ(𝒜^{N, -1}) ↔ 8 ∣ N`,
- whenever `¬ (8 ∣ N)`, there is NO bosonic spin-preserving bijection `SU(N)_1 ≃ 𝒜^{N, -1}`
  without stabilizing by `⊠ sVec`. -/
theorem sunOne_even_bosonic_obstruction {N : ℕ} [NeZero N] (heven : Even N) :
    sunOneChiralPhase N / evenChiralCentralPhase N (-1) =
      Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) / 8) ∧
    (sunOneChiralPhase N = evenChiralCentralPhase N (-1) ↔ 8 ∣ N) ∧
    (¬ (8 ∣ N) → ¬ ∃ f : ZMod N ≃ ZMod N, ∀ a : ZMod N, evenTheta N (-1) (f a) = sunOneTheta N a) := by
  have hratio : sunOneChiralPhase N / evenChiralCentralPhase N (-1) =
      Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) / 8) := by
    rw [sunOneChiralPhase_eq, (evenGaussSum_neg_one heven).2, ← Complex.exp_sub]
    congr 1; push_cast; ring
  have hiff : sunOneChiralPhase N = evenChiralCentralPhase N (-1) ↔ 8 ∣ N := by
    have hne : evenChiralCentralPhase N (-1) ≠ 0 := by
      rw [(evenGaussSum_neg_one heven).2]; exact Complex.exp_ne_zero _
    rw [← div_eq_one_iff_eq hne, hratio, Complex.exp_eq_one_iff]
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨q, hq⟩ => ⟨(q : ℤ), by rw [show (N : ℂ) = 8 * (q : ℂ) by exact_mod_cast hq]; push_cast; ring⟩⟩
    have hdiv : (N : ℂ) / 8 = (k : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hk)
    have hint : (N : ℤ) = 8 * k := by exact_mod_cast (show ((N : ℤ) : ℂ) = ((8 * k : ℤ) : ℂ) by push_cast; linear_combination 8 * hdiv)
    exact ⟨k.toNat, by omega⟩
  refine ⟨hratio, hiff, fun hndvd ⟨f, hf⟩ => hndvd (hiff.mp ?_)⟩
  have hGeq : sunOneGaussSum N = evenGaussSum N (-1) := by
    unfold sunOneGaussSum evenGaussSum
    rw [← Fintype.sum_equiv f (fun a => evenTheta N (-1) (f a)) (fun b => evenTheta N (-1) b) (fun _ => rfl)]
    exact Finset.sum_congr rfl fun a _ => (hf a).symm
  unfold sunOneChiralPhase evenChiralCentralPhase; rw [hGeq]

/-- **Explicit `N = 2` Semion vs. Anti-Semion Separation:** `SU(2)_1` (`θ(1) = i`) is NOT
spin-equivalent to `𝒜^{2, -1}` (`θ(1) = -i`) without tensoring with `sVec`. -/
theorem sunOne_two_not_spin_evenNegOne :
    sunOneTheta 2 1 = Complex.I ∧ evenTheta 2 (-1) 1 = -Complex.I ∧
    ¬ ∃ f : ZMod 2 → ZMod 2, ∀ a : ZMod 2, evenTheta 2 (-1) (f a) = sunOneTheta 2 a := by
  have h1 : sunOneTheta 2 1 = Complex.I := by
    unfold sunOneTheta; simp only [ZMod.val_one, Nat.cast_one, Nat.cast_ofNat]
    rw [show Real.pi * Complex.I * (1 * (2 - 1)) / 2 = Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have hm1 : evenTheta 2 (-1) 1 = -Complex.I := by
    rw [← evenTheta_star]
    have hp : evenTheta 2 1 1 = Complex.I := by
      unfold evenTheta; simp only [ZMod.val_one, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
      rw [show Real.pi * Complex.I * 1 * 1 ^ 2 / 2 = Real.pi / 2 * Complex.I by ring,
        Complex.exp_pi_div_two_mul_I]
    rw [hp, Complex.star_def, Complex.conj_I]
  refine ⟨h1, hm1, fun ⟨f, hf⟩ => ?_⟩
  have h := hf 1
  rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (f 1) with h0 | h1'
  · rw [h0, evenTheta_zero, h1] at h; simpa using congrArg Complex.re h
  · rw [h1', hm1, h1] at h; have hi := congrArg Complex.im h; norm_num at hi

/-- **Exact `N = 2` Cross-Check with `SU(2)_k` at `k = 1` (`SU2LevelKMTC.lean`):**
`sunOneTheta 2`, `sunOneS 2`, and `sunOneChiralPhase 2` match `su2kTwist 1`, `su2kS 1`, and
`su2kChiralPhase 1` identically via `su2Level1EquivSemion`. -/
theorem sunOne_two_eq_su2_level1 :
    (∀ a : Fin 2, sunOneTheta 2 (su2Level1EquivSemion a) = su2kTwist 1 a) ∧
    (∀ a b : Fin 2, sunOneS 2 (su2Level1EquivSemion a) (su2Level1EquivSemion b) = su2kS 1 a b) ∧
    sunOneChiralPhase 2 = su2kChiralPhase 1 := by
  have hm := su2_level1_semion_match
  have hth : ∀ x : ZMod 2, sunOneTheta 2 x = evenTheta 2 1 x := fun x => by
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) x with rfl | rfl
    · rw [sunOneTheta_zero, evenTheta_zero]
    · unfold sunOneTheta evenTheta; simp only [ZMod.val_one, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
      congr 1; ring
  have hS : sunOneS 2 = sMatrix 2 1 := by
    ext x y; simp only [sunOneS, sMatrix, Matrix.of_apply, tqftBraiding]
    rw [show ((-1 : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) by decide]
  refine ⟨fun a => by rw [hth, hm.2.2 a], fun a b => by rw [hS, hm.2.1 a b], ?_⟩
  rw [sunOneChiralPhase_eq, su2kChiralPhase, hm.1]; congr 1; push_cast; ring

/-! ### 4. Master Summary Theorem for All-Rank `SU(N)_1` MTCs -/

/-- **Master Summary Theorem for All-Rank `SU(N)_1` Chern–Simons MTCs (`N ≥ 2`):**
Combines modularity, the exact all-`N` Verlinde formula, the exact all-`N` Gauss–Milgram sum
and chiral central charge `c_- ≡ N - 1 (mod 8)`, the exact bosonic/spin gapped boundary
classification (`∃ m, Odd m ∧ N = m²`), the all-`N` odd/even Hsin–Seiberg level–rank duality
`SU(N)_1 ↔ U(1)_{-N}`, and the exact `SU(2)_1` cross-check. -/
theorem sun_level_one_mtc_master :
    (∀ (N : ℕ) [NeZero N],
      (sunOneS N)ᵀ = sunOneS N ∧ (sunOneS N)ᴴ * sunOneS N = 1 ∧
      sunOneS N * sunOneS N = chargeConjMatrix N ∧ (sunOneS N) ^ 4 = 1 ∧
      (∀ a b : ZMod N, sunOneTheta N (a + b) = sunOneTheta N a * sunOneTheta N b * tqftBraiding N (-1) a b) ∧
      (∀ a b c : ZMod N,
        ∑ m : ZMod N, sunOneS N a m * sunOneS N b m * star (sunOneS N c m) / sunOneS N 0 m =
          if a + b = c then 1 else 0) ∧
      sunOneGaussSum N =
        (Real.sqrt (N : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((N : ℤ) - 1 : ℤ) : ℂ) / 8) ∧
      (sunOneS N * sunOneT N) ^ 3 = sunOneChiralPhase N • (1 : Matrix (ZMod N) (ZMod N) ℂ) ∧
      ((sunOneS N)ᴴ * sunOneT N) ^ 3 = sunOneChiralPhase N • (sunOneS N * sunOneS N) ∧
      (sunOneChiralPhase N = 1 ↔ 8 ∣ (N - 1)) ∧
      ((∃ L : AddSubgroup (ZMod N), IsBosonicLagrangianSUNOne N L) ↔ ∃ m : ℕ, Odd m ∧ N = m ^ 2)) ∧
    (∀ (N : ℕ), 1 ≤ N → Odd N → ∀ a : ZMod N, sunOneTheta N a = tqftHalfSpin N (-1) a) ∧
    (∀ (N : ℕ) [NeZero N], 2 ≤ N → Even N →
      (∃ Φ : (ZMod N × ZMod 2) ≃+ (ZMod N × ZMod 2),
        (∀ x, spinProductTheta (evenTheta N (-1)) (Φ x) = spinProductTheta (sunOneTheta N) x) ∧
        (∀ x y, spinProductBraiding (tqftBraiding N (-1)) (Φ x) (Φ y) =
          spinProductBraiding (tqftBraiding N (-1)) x y)) ∧
      (¬ (8 ∣ N) → ¬ ∃ f : ZMod N ≃ ZMod N, ∀ a : ZMod N, evenTheta N (-1) (f a) = sunOneTheta N a)) ∧
    ((∀ a : Fin 2, sunOneTheta 2 (su2Level1EquivSemion a) = su2kTwist 1 a) ∧
      (∀ a b : Fin 2, sunOneS 2 (su2Level1EquivSemion a) (su2Level1EquivSemion b) = su2kS 1 a b) ∧
      sunOneChiralPhase 2 = su2kChiralPhase 1) := by
  refine ⟨fun N _ => ?_, fun N hN hodd a => sunOneTheta_eq_tqftHalfSpin_of_odd hN hodd a,
    fun N _ hN2 heven => ⟨⟨levelRankSpinEquiv heven,
      levelRankSpinEquiv_preserves_spin hN2 heven,
      levelRankSpinEquiv_preserves_braiding heven⟩,
      (sunOne_even_bosonic_obstruction heven).2.2⟩,
    sunOne_two_eq_su2_level1⟩
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hmod := sunOne_modular_ST_cube N
  exact ⟨sunOneS_transpose N, sunOneS_unitary.1, sunOneS_sq, sunOneS_pow_four,
    sunOneTheta_add hN, sunOne_verlinde, sunOneGaussSum_eq N, hmod.1, hmod.2.2,
    sunOneChiralPhase_eq_one_iff, sunOne_bosonic_lagrangian_iff hN⟩

end EverythingIsALie.TQFT.SUNLevelOne
