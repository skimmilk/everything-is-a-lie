/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Factorization.Basic
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.RealProjStiefelWhitney
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.DoldStiefelWhitney
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.SymmetricCharNumbers
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.WaringAndBinomial

/-!
# Thom's Generators and Injectivity of `𝔽₂[x_i : i ≠ 2^j - 1] → 𝔑_*`

Computes the primitive symmetric characteristic numbers `s_d` on real projective spaces `ℝℙ^{2k}`
and smooth Dold manifolds `P(2^r - 1, 2^r s)`, constructs the Thom generator algebra homomorphism
`thomGeneratorRingHom : MvPolynomial ThomGenIdx (ZMod 2) →ₐ[ZMod 2] UnorientedBordismRing`,
and proves its injectivity:

1. `sNumber_realProj_singleton`: `s_N[ℝℙ^N] = (N + 1 : ZMod 2)` for `N ≥ 1`, hence
   `s_{2k}[ℝℙ^{2k}] = 1` for `k ≥ 1`.
2. `sNumber_dold_singleton` and `sNumber_dold_generator`: `s_{m + 2n}[P(m, n)]` for all `n ≥ 1`,
   and `s_{2^r(2s+1) - 1}[P(2^r - 1, 2^r s)] = 1` for all `r ≥ 1, s ≥ 1`.
3. `thomGeneratorRingHom_injective`: injectivity of
   `thomGeneratorRingHom : MvPolynomial {i : ℕ // ¬ ∃ j : ℕ, i + 1 = 2 ^ j} (ZMod 2) →ₐ[ZMod 2] UnorientedBordismRing`,
   with concrete low-degree sanity checks on `[ℝℙ²]`, `[ℝℙ⁴]`, `[ℝℙ² × ℝℙ²]`, and `[P(1, 2)]`.
-/

noncomputable section

open CategoryTheory Opposite DirectSum
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.ThomGenerators

open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.Dold
open SymmetryPhysics.Topology.GeometricBordism.DoldSW
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.GeometricBordism.ProductSW
open SymmetryPhysics.Topology.GeometricBordism.RealProjSW
open SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitney
open SymmetryPhysics.Topology.GeometricBordism.SymmetricChar

/-! ### 1. Primitive Symmetric Characteristic Numbers of Real Projective Spaces `ℝℙ^N` -/

private lemma esymm_const_roots {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (m r : ℕ) (x : R) :
    (Finset.univ.val.map (fun _ : Fin m => x)).esymm r = (Nat.choose m r : ZMod 2) • x ^ r := by
  rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin m) (ZMod 2) r (fun _ : Fin m => x),
    MvPolynomial.esymm, map_sum]
  have hterm : ∀ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
      MvPolynomial.aeval (R := ZMod 2) (fun _ : Fin m => x) (∏ i ∈ s, MvPolynomial.X i) = x ^ r :=
    fun s hs => by rw [Finset.mem_powersetCard] at hs; rw [map_prod]; simp [hs.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
    ← Nat.cast_smul_eq_nsmul (ZMod 2)]

/-- Primitive symmetric characteristic number of `ℝℙ^N`: `s_N[ℝℙ^N] = (N + 1 : ZMod 2)` for `N ≥ 1`. -/
theorem sNumber_realProj_singleton {N : ℕ} (hN : 0 < N) :
    sNumber N (RealProjManifold N) {N} = (N + 1 : ZMod 2) := by
  let t : Fin (N + 1) → Mod2CohomologyRing (TopCat.of (RealProjManifold N)) := fun _ => rpRingGen N
  have hsw : (fun i : Fin N => swClassRing N (RealProjManifold N) (i.val + 1)) =
      fun i : Fin N => (Finset.univ.val.map t).esymm (i.val + 1) := by
    funext i; rw [swClassRing, swClass_realProj_ring, esymm_const_roots]
  rw [sNumber, hsw, sPoly_aeval_roots N {N} (by simp) t, monomialSymm_singleton (Fin (N + 1)) hN,
    map_sum]
  simp_rw [map_pow, MvPolynomial.aeval_X]
  dsimp only [t]
  rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul (ZMod 2), map_smul, rpRingGen_pow,
    manifoldEvalRing, evalDegree_of_self, manifoldEval_rpSingularGenPow, smul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one]

/-- Every even-dimensional projective space `ℝℙ^{2k}` (`k ≥ 1`) has `s_{2k}[ℝℙ^{2k}] = 1`. -/
theorem sNumberRingHom_rp_even {k : ℕ} (hk : 0 < k) :
    sNumberRingHom {2 * k} (rpRingClass (2 * k)) = 1 := by
  rw [rpRingClass, sNumberRingHom_of_mk_eq {2 * k} (by simp) (rpHausdorffManifold (2 * k))]
  change sNumber (2 * k) (RealProjManifold (2 * k)) {2 * k} = 1
  rw [sNumber_realProj_singleton (by omega), Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl,
    zero_mul, zero_add]

/-! ### 2. Primitive `s`-Numbers of Dold Manifolds `P(m, n)` -/

private lemma swClass_dold_eq_coeff (m n r : ℕ) :
    swClassRing (m + 2 * n) (DoldManifold m n) r =
      ((1 + Polynomial.C (doldRingC m n) * Polynomial.X) ^ m *
        (1 + Polynomial.C (doldRingC m n) * Polynomial.X +
          Polynomial.C (doldRingD m n) * Polynomial.X ^ 2) ^ (n + 1)).coeff r := by
  let R := Mod2CohomologyRing (TopCat.of (DoldManifold m n))
  let P : Polynomial R :=
    (1 + Polynomial.C (doldRingC m n) * Polynomial.X) ^ m *
      (1 + Polynomial.C (doldRingC m n) * Polynomial.X + Polynomial.C (doldRingD m n) * Polynomial.X ^ 2) ^ (n + 1)
  have hhom_mul : ∀ {p q : Polynomial R},
      (∀ k, ∃ x, p.coeff k = DirectSum.of _ k x) → (∀ k, ∃ y, q.coeff k = DirectSum.of _ k y) →
      ∀ k, ∃ z, (p * q).coeff k = DirectSum.of _ k z := fun {p q} hp hq k => by
    rw [Polynomial.coeff_mul]
    have hsum : ∀ (S : Finset (ℕ × ℕ)), (∀ u ∈ S, u.1 + u.2 = k) →
        ∃ z, ∑ u ∈ S, p.coeff u.1 * q.coeff u.2 = DirectSum.of _ k z := fun S => by
      classical
      induction S using Finset.induction_on with
      | empty => intro _; exact ⟨0, by simp⟩
      | insert u S hu ih =>
        intro hS
        obtain ⟨z₁, hz₁⟩ := ih fun v hv => hS v (Finset.mem_insert_of_mem hv)
        obtain ⟨x, hx⟩ := hp u.1; obtain ⟨y, hy⟩ := hq u.2
        have hku : u.1 + u.2 = k := hS u (Finset.mem_insert_self u S)
        refine ⟨SingularCohomology.cohomologyCast _ _ hku (SingularCohomology.cup x y) + z₁, ?_⟩
        rw [Finset.sum_insert hu, hz₁, hx, hy, Mod2CohomologyRing.of_mul_of,
          ← of_cohomologyCast _ hku, map_add]
    exact hsum _ fun u hu => Finset.mem_antidiagonal.mp hu
  have hhom_pow : ∀ {p : Polynomial R}, (∀ k, ∃ x, p.coeff k = DirectSum.of _ k x) →
      ∀ e k, ∃ z, (p ^ e).coeff k = DirectSum.of _ k z := fun {p} hp e => by
    induction e with
    | zero =>
      intro k; rw [pow_zero, Polynomial.coeff_one]
      split_ifs with h0
      · subst h0; exact ⟨SingularCohomology.cohomologyOne _ _, rfl⟩
      · exact ⟨0, (map_zero _).symm⟩
    | succ e ih => rw [pow_succ]; exact hhom_mul ih hp
  have hhom_lin : ∀ k, ∃ x, (1 + Polynomial.C (doldRingC m n) * Polynomial.X).coeff k = DirectSum.of _ k x := by
    intro k; cases k with
    | zero => exact ⟨SingularCohomology.cohomologyOne _ _, by simp [Polynomial.coeff_one]; rfl⟩
    | succ k' => cases k' with
      | zero => exact ⟨PoincareDuality.topCohomologyEquivSingular (DoldManifold m n) 1 (doldC m n),
          by simp [Polynomial.coeff_one, doldRingC]⟩
      | succ k'' => exact ⟨0, by simp [Polynomial.coeff_one]⟩
  have hhom_quad : ∀ k, ∃ x,
      (1 + Polynomial.C (doldRingC m n) * Polynomial.X + Polynomial.C (doldRingD m n) * Polynomial.X ^ 2).coeff k =
        DirectSum.of _ k x := by
    intro k; cases k with
    | zero => exact ⟨SingularCohomology.cohomologyOne _ _, by simp [Polynomial.coeff_one]; rfl⟩
    | succ k' => cases k' with
      | zero => exact ⟨PoincareDuality.topCohomologyEquivSingular (DoldManifold m n) 1 (doldC m n),
          by simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, doldRingC]⟩
      | succ k'' => cases k'' with
        | zero => exact ⟨PoincareDuality.topCohomologyEquivSingular (DoldManifold m n) 2 (doldD m n),
            by simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, doldRingD]⟩
        | succ k''' => exact ⟨0, by simp [Polynomial.coeff_one]⟩
  have hhom_P : ∀ k, ∃ x, P.coeff k = DirectSum.of _ k x :=
    hhom_mul (hhom_pow hhom_lin m) (hhom_pow hhom_quad (n + 1))
  have heval1 : P.eval 1 = (1 + doldRingC m n) ^ m * (1 + doldRingC m n + doldRingD m n) ^ (n + 1) := by
    simp [P]
  have hcomp := congrArg (fun u : R => u r) (Polynomial.eval_eq_sum_range (p := P) (x := 1))
  rw [heval1] at hcomp
  have hrhs : (∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * 1 ^ k) r = (P.coeff r) r := by
    simp_rw [one_pow, mul_one]
    have hsum_app : ∀ (S : Finset ℕ), (∑ k ∈ S, P.coeff k) r = ∑ k ∈ S, (P.coeff k) r := fun S => by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
    rw [hsum_app]
    by_cases hr : r < P.natDegree + 1
    · rw [Finset.sum_eq_single r (fun k _ hkr => by
          obtain ⟨x, hx⟩ := hhom_P k; rw [hx, DirectSum.of_eq_of_ne _ _ _ hkr.symm])
        (fun hnot => absurd (Finset.mem_range.mpr hr) hnot)]
    · rw [Finset.sum_eq_zero fun k hk => by
        obtain ⟨x, hx⟩ := hhom_P k; rw [hx, DirectSum.of_eq_of_ne _ _ _ (by rw [Finset.mem_range] at hk; omega)],
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; rfl
  obtain ⟨z, hz⟩ := hhom_P r
  rw [swClassRing, swClass_dold_eq_component m n r, hcomp, hrhs, hz, DirectSum.of_eq_same]

/-- Primitive symmetric characteristic number of `P(m, n)` (`n ≥ 1`):
`s_{m + 2n}[P(m, n)] = (n + 1) · (C(m + n, n) + C(m + n - 1, n - 1))` in `ZMod 2`. -/
theorem sNumber_dold_singleton (m n : ℕ) (hn : 1 ≤ n) :
    sNumber (m + 2 * n) (DoldManifold m n) {m + 2 * n} =
      (n + 1 : ZMod 2) * (waringCoeffNat (m + 2 * n) n : ZMod 2) := by
  let D := m + 2 * n
  let c := doldRingC m n
  let d := doldRingD m n
  have haeval := aeval_sPoly_dold_splitting m n hn c d (doldRingC_pow_of_gt m n (by omega))
    (fun i : Fin D => swClassRing D (DoldManifold m n) (i.val + 1))
    (fun i => swClass_dold_eq_coeff m n (i.val + 1))
  rw [sNumber, haeval, waringPoly_eq_sum c d D (by omega : 1 ≤ D), map_smul, map_sum, smul_eq_mul]
  congr 1
  simp_rw [map_smul]
  have heval_term : ∀ b ∈ Finset.range (D / 2 + 1),
      manifoldEvalRing D (DoldManifold m n) (c ^ (D - 2 * b) * d ^ b) = if b = n then 1 else 0 := fun b _ => by
    change doldEvalTop m n (doldRingC m n ^ (D - 2 * b) * doldRingD m n ^ b) = _
    rw [doldEvalTop_monomial]
    by_cases hbn : b = n
    · subst hbn; rw [if_pos ⟨by omega, rfl⟩, if_pos rfl]
    · rw [if_neg (fun h => hbn h.2), if_neg hbn]
  rw [Finset.sum_congr rfl fun b hb => by rw [heval_term b hb],
    Finset.sum_eq_single n (fun b _ hbn => by rw [if_neg hbn, smul_zero])
      (fun hnot => absurd (Finset.mem_range.mpr (by omega)) hnot),
    if_pos rfl, smul_eq_mul, mul_one]

/-- Every odd-dimensional Thom Dold generator `P(2^r - 1, 2^r s)` (`r ≥ 1, s ≥ 1`) satisfies
`s_{2^r(2s + 1) - 1}[P(2^r - 1, 2^r s)] = 1`. -/
theorem sNumber_dold_generator {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    sNumber ((2 ^ r - 1) + 2 * (2 ^ r * s)) (DoldManifold (2 ^ r - 1) (2 ^ r * s))
      {(2 ^ r - 1) + 2 * (2 ^ r * s)} = 1 := by
  have h2r : 2 ≤ 2 ^ r := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hr)
  have hn : 1 ≤ 2 ^ r * s := Nat.mul_pos (by omega) hs
  rw [sNumber_dold_singleton (2 ^ r - 1) (2 ^ r * s) hn]
  obtain ⟨u, hu⟩ : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
  have hu1 : 1 ≤ u := by omega
  have hus : 1 ≤ u * s := Nat.mul_pos hu1 hs
  have hn1 : ((2 ^ r * s : ℕ) + 1 : ZMod 2) = 1 := by
    rw [hu, show 2 * u * s = 2 * (u * s) by ring, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl,
      zero_mul, zero_add]
  rw [hn1, one_mul]
  have hw : waringCoeffNat ((2 ^ r - 1) + 2 * (2 ^ r * s)) (2 ^ r * s) =
      Nat.choose (2 ^ r * s + (2 ^ r - 1)) (2 ^ r * s) +
      Nat.choose (2 * (u * (s + 1) - 1)) (2 * (u * s - 1) + 1) := by
    simp only [waringCoeffNat, if_pos (by omega : 2 * (2 ^ r * s) ≤ (2 ^ r - 1) + 2 * (2 ^ r * s)),
      if_neg (by omega : 2 ^ r * s ≠ 0)]
    congr 1
    · congr 1; omega
    · congr 1
      · rw [hu, mul_assoc 2 u s, mul_add, mul_one]; omega
      · rw [hu, mul_assoc 2 u s]; omega
  rw [hw, Nat.cast_add, choose_two_pow_block_zmod2 r s, choose_even_odd_zmod2, add_zero]

/-! ### 3. Thom Generators, `thomGeneratorRingHom`, and Injectivity -/

/-- The smooth Dold manifold `P(m, n)` as a Hausdorff singular manifold over a point. -/
def doldHausdorffManifold (m n : ℕ) :
    HausdorffSingularManifold.{0} PUnit.{1} ((⊤ : ℕ∞) : WithTop ℕ∞)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (m + 2 * n)))) where
  M := DoldManifold m n
  f := fun _ => PUnit.unit
  hf := continuous_const

/-- The bordism ring class `[P(m, n)] ∈ 𝔑_*` of the smooth Dold manifold `P(m, n)`. -/
def doldRingClass (m n : ℕ) : UnorientedBordismRing :=
  DirectSum.of (fun k => UnorientedBordismGroup k PUnit.{1}) (m + 2 * n)
    (UnorientedBordismGroupK.mk (doldHausdorffManifold m n))

/-- Index set `{i : ℕ // ¬ ∃ j : ℕ, i + 1 = 2 ^ j}` of Thom's polynomial generators of `𝔑_*`. -/
abbrev ThomGenIdx : Type := {i : ℕ // ¬ ∃ j : ℕ, i + 1 = 2 ^ j}

/-- Thom's geometric generator in dimension `i` (`i ≠ 2^j - 1`):
- `[ℝℙ^i]` when `i` is even;
- `[P(2^r - 1, 2^r s)]` when `i` is odd with `i + 1 = 2^r (2s + 1)` (`r ≥ 1, s ≥ 1`). -/
def thomGenerator (i : ThomGenIdx) : UnorientedBordismRing :=
  if Even i.val then
    rpRingClass i.val
  else
    let r := (i.val + 1).factorization 2
    let s := ((i.val + 1) / 2 ^ r - 1) / 2
    doldRingClass (2 ^ r - 1) (2 ^ r * s)

private lemma thomGenerator_spec (i : ThomGenIdx) :
    0 < i.val ∧
    (∃ x : UnorientedBordismGroup i.val PUnit.{1},
      thomGenerator i = DirectSum.of (fun k => UnorientedBordismGroup k PUnit.{1}) i.val x) ∧
    sNumberRingHom {i.val} (thomGenerator i) = 1 := by
  have hi2 : 2 ≤ i.val := by
    by_contra h
    have : i.val = 0 ∨ i.val = 1 := by omega
    rcases this with h0 | h1
    · exact i.2 ⟨0, by omega⟩
    · exact i.2 ⟨1, by omega⟩
  by_cases hev : Even i.val
  · have ⟨k, hk⟩ := hev
    have hk_eq : i.val = 2 * k := by omega
    have hk_pos : 0 < k := by omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [thomGenerator, if_pos hev, rpRingClass]
      exact ⟨UnorientedBordismGroupK.mk (rpHausdorffManifold i.val), rfl⟩
    · rw [thomGenerator, if_pos hev, hk_eq]
      exact sNumberRingHom_rp_even hk_pos
  · have hodd : ¬ Even i.val := hev
    let r := (i.val + 1).factorization 2
    let q := (i.val + 1) / 2 ^ r
    let s := (q - 1) / 2
    have hpos : i.val + 1 ≠ 0 := by omega
    have hdvd : 2 ^ r ∣ i.val + 1 := Nat.ordProj_dvd (i.val + 1) 2
    have hr1 : 1 ≤ r := by
      have h2dvd : 2 ∣ i.val + 1 := by
        rcases Nat.not_even_iff_odd.mp hodd with ⟨m, hm⟩
        exact ⟨m + 1, by omega⟩
      exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hpos).mp h2dvd
    have hmul : 2 ^ r * q = i.val + 1 := Nat.mul_div_cancel' hdvd
    have hq_odd : ¬ 2 ∣ q := by
      intro h2q
      have hdvd2 : 2 ^ (r + 1) ∣ i.val + 1 := by
        rcases h2q with ⟨t, ht⟩
        exact ⟨t, by rw [← hmul, ht]; ring⟩
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos).mp hdvd2
      omega
    have hq_pos : 0 < q := by
      by_contra h0
      have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
      rw [hq0, mul_zero] at hmul; omega
    have hq_mod : q % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
      · exact absurd (Nat.dvd_of_mod_eq_zero h0) hq_odd
      · exact h1
    have hq_ne1 : q ≠ 1 := fun hq1 => i.2 ⟨r, by rw [← hmul, hq1, mul_one]⟩
    have hq_ge3 : 3 ≤ q := by omega
    have hs1 : 1 ≤ s := by dsimp only [s]; omega
    have hdim : (2 ^ r - 1) + 2 * (2 ^ r * s) = i.val := by
      have h2r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hq_eq : 2 * s + 1 = q := by dsimp only [s]; omega
      have hmul_eq : 2 ^ r * q = 2 * (2 ^ r * s) + 2 ^ r := by rw [← hq_eq]; ring
      omega
    refine ⟨by omega, ?_, ?_⟩
    · simp only [thomGenerator, if_neg hodd, doldRingClass]
      exact ⟨bordismCast hdim (UnorientedBordismGroupK.mk (doldHausdorffManifold (2 ^ r - 1) (2 ^ r * s))),
        (of_bordismCast hdim _).symm⟩
    · simp only [thomGenerator, if_neg hodd, doldRingClass]
      rw [sNumberRingHom_of_mk_eq {i.val} (by simp [hdim]) (doldHausdorffManifold (2 ^ r - 1) (2 ^ r * s))]
      change sNumber ((2 ^ r - 1) + 2 * (2 ^ r * s)) (DoldManifold (2 ^ r - 1) (2 ^ r * s)) {i.val} = 1
      rw [← hdim]
      exact sNumber_dold_generator hr1 hs1

/-- Thom's algebra homomorphism `𝔽₂[x_i : i ≠ 2^j - 1] →ₐ[𝔽₂] 𝔑_*` sending `X_i` to
`thomGenerator i`. -/
def thomGeneratorRingHom :
    MvPolynomial ThomGenIdx (ZMod 2) →ₐ[ZMod 2] UnorientedBordismRing :=
  MvPolynomial.aeval thomGenerator

/-- **Thom's Theorem (Generator Independence Half):**
the algebra homomorphism `𝔽₂[x_i : i ≠ 2^j - 1] →ₐ[𝔽₂] 𝔑_*` sending `X_i` to `[ℝℙ^{2k}]` (even `i`)
or `[P(2^r - 1, 2^r s)]` (odd `i = 2^r(2s + 1) - 1`) is injective. -/
theorem thomGeneratorRingHom_injective : Function.Injective thomGeneratorRingHom := by
  classical
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  let P : ℕ → Prop := fun k => ¬ ∃ j : ℕ, k + 1 = 2 ^ j
  let g : ℕ → UnorientedBordismRing := fun k => if h : P k then thomGenerator ⟨k, h⟩ else 0
  have hg : ∀ k, P k → 0 < k ∧
      (∃ x : UnorientedBordismGroup k PUnit.{1},
        g k = DirectSum.of (fun n => UnorientedBordismGroup n PUnit.{1}) k x) ∧
      sNumberRingHom {k} (g k) = 1 := fun k hk => by
    simp only [g, dif_pos hk]; exact thomGenerator_spec ⟨k, hk⟩
  let multOf : (ThomGenIdx →₀ ℕ) → Multiset ℕ := fun f =>
    ∑ i ∈ f.support, Multiset.replicate (f i) i.val
  have hmult_P : ∀ f : ThomGenIdx →₀ ℕ, ∀ k ∈ multOf f, P k := fun f => by
    dsimp only [multOf]
    induction f.support using Finset.induction_on with
    | empty => intro k hk; simp at hk
    | insert a s ha ih =>
      intro k hk
      rw [Finset.sum_insert ha, Multiset.mem_add] at hk
      rcases hk with hka | hks
      · rw [Multiset.eq_of_mem_replicate hka]; exact a.2
      · exact ih k hks
  have hmult_pos : ∀ f : ThomGenIdx →₀ ℕ, ∀ k ∈ multOf f, 0 < k := fun f k hk =>
    (hg k (hmult_P f k hk)).1
  have hmult_inj : Function.Injective multOf := fun f₁ f₂ h => by
    ext i
    have hc := congrArg (Multiset.count i.val) h
    have hcount : ∀ f : ThomGenIdx →₀ ℕ, Multiset.count i.val (multOf f) = f i := fun f => by
      simp only [multOf, Multiset.count_sum', Multiset.count_replicate]
      by_cases hi : i ∈ f.support
      · rw [Finset.sum_eq_single i (fun j _ hji => if_neg (fun hval => hji (Subtype.ext hval)))
          (fun hnot => absurd hi hnot), if_pos rfl]
      · rw [Finset.sum_eq_zero fun j hj => if_neg (fun hval => hi (by rwa [← Subtype.ext hval])),
          Finsupp.notMem_support_iff.mp hi]
    rwa [hcount f₁, hcount f₂] at hc
  have hmon_eq : ∀ f : ThomGenIdx →₀ ℕ,
      thomGeneratorRingHom (MvPolynomial.monomial f 1) = ((multOf f).map g).prod := fun f => by
    rw [thomGeneratorRingHom, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
    dsimp only [multOf]
    induction f.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have haP : P a.val := a.2
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, ih,
        Multiset.map_replicate, Multiset.prod_replicate, show g a.val = thomGenerator a by simp [g, haP]]
  have hsupp_ne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp0
  obtain ⟨f₀, hf₀, hmin⟩ := Finset.exists_min_image p.support (fun f => (multOf f).card) hsupp_ne
  have hzero : sNumberRingHom (multOf f₀) (thomGeneratorRingHom p) = 0 := by rw [hp, map_zero]
  rw [p.as_sum, map_sum, map_sum] at hzero
  have hterm : ∀ f ∈ p.support,
      sNumberRingHom (multOf f₀) (thomGeneratorRingHom (MvPolynomial.monomial f (p.coeff f))) =
        if f = f₀ then 1 else 0 := fun f hf => by
    have hc1 : p.coeff f = 1 := by
      have h0 := MvPolynomial.mem_support_iff.mp hf
      generalize p.coeff f = c at h0 ⊢; revert c h0; decide
    rw [hc1, hmon_eq f]
    have hle : (multOf f₀).card ≤ (multOf f).card := hmin f hf
    by_cases heq : (multOf f₀).card = (multOf f).card
    · rw [(sNumberRingHom_prod_generators P g hg (multOf f) (hmult_P f) (multOf f₀) (hmult_pos f₀)).2 heq]
      by_cases hf0 : f = f₀
      · subst hf0; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg (fun h => hf0 (hmult_inj h.symm)), if_neg hf0]
    · have hlt : (multOf f₀).card < (multOf f).card := lt_of_le_of_ne hle heq
      rw [(sNumberRingHom_prod_generators P g hg (multOf f) (hmult_P f) (multOf f₀) (hmult_pos f₀)).1 hlt,
        if_neg (fun h => heq (congrArg (fun u => (multOf u).card) h.symm))]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' p.support f₀, if_pos hf₀] at hzero
  exact absurd hzero (by decide)

/-! ### 4. Concrete Low-Degree Non-Vacuous Sanity Checks -/

private def idx2 : ThomGenIdx := ⟨2, fun ⟨j, hj⟩ => by
  have : j ≤ 2 := by
    by_contra h
    have : 2 ^ 3 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  interval_cases j <;> omega⟩

private def idx4 : ThomGenIdx := ⟨4, fun ⟨j, hj⟩ => by
  have : j ≤ 3 := by
    by_contra h
    have : 2 ^ 4 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  interval_cases j <;> omega⟩

private def idx5 : ThomGenIdx := ⟨5, fun ⟨j, hj⟩ => by
  have : j ≤ 3 := by
    by_contra h
    have : 2 ^ 4 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  interval_cases j <;> omega⟩

private lemma thomGenerator_idx2 : thomGenerator idx2 = rpRingClass 2 := by
  have hev : Even (2 : ℕ) := ⟨1, rfl⟩
  simp [thomGenerator, idx2, hev]

private lemma thomGenerator_idx4 : thomGenerator idx4 = rpRingClass 4 := by
  have hev : Even (4 : ℕ) := ⟨2, rfl⟩
  simp [thomGenerator, idx4, hev]

private lemma thomGenerator_idx5 : thomGenerator idx5 = doldRingClass 1 2 := by
  have hodd : ¬ Even (5 : ℕ) := by decide
  have hr : (6 : ℕ).factorization 2 = 1 := by
    have h6 : (6 : ℕ) = 2 ^ 1 * 3 := by norm_num
    rw [h6, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ (2 : ℕ) ∣ 3), add_zero]
  simp [thomGenerator, idx5, hodd, hr]

/-- Concrete low-degree witnesses in `𝔑_*`:
`[ℝℙ²] ≠ 0`, `[ℝℙ⁴] ≠ 0`, `[ℝℙ² × ℝℙ²] ≠ 0`, `[P(1, 2)] ≠ 0`, and linear independence of
`[ℝℙ⁴]` and `[ℝℙ² × ℝℙ²]` over `𝔽₂`. -/
theorem thomGenerators_lowDim_sanity :
    rpRingClass 2 ≠ 0 ∧
    rpRingClass 4 ≠ 0 ∧
    rpRingClass 2 * rpRingClass 2 ≠ 0 ∧
    doldRingClass 1 2 ≠ 0 ∧
    (∀ a b : ZMod 2, a • rpRingClass 4 + b • (rpRingClass 2 * rpRingClass 2) = 0 → a = 0 ∧ b = 0) := by
  have hne : ∀ (q : MvPolynomial ThomGenIdx (ZMod 2)), q ≠ 0 → thomGeneratorRingHom q ≠ 0 :=
    fun q hq h0 => hq (thomGeneratorRingHom_injective (h0.trans (map_zero _).symm))
  have hXne : ∀ i : ThomGenIdx, (MvPolynomial.X i : MvPolynomial ThomGenIdx (ZMod 2)) ≠ 0 := fun i h => by
    have := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) h
    simp [MvPolynomial.coeff_X] at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← thomGenerator_idx2]
    simpa [thomGeneratorRingHom] using hne (MvPolynomial.X idx2) (hXne idx2)
  · rw [← thomGenerator_idx4]
    simpa [thomGeneratorRingHom] using hne (MvPolynomial.X idx4) (hXne idx4)
  · rw [← thomGenerator_idx2, ← pow_two]
    have hsq : (MvPolynomial.X idx2 : MvPolynomial ThomGenIdx (ZMod 2)) ^ 2 ≠ 0 := fun h => by
      have := congrArg (MvPolynomial.coeff (Finsupp.single idx2 2)) h
      simp [MvPolynomial.X_pow_eq_monomial] at this
    simpa [thomGeneratorRingHom] using hne (MvPolynomial.X idx2 ^ 2) hsq
  · rw [← thomGenerator_idx5]
    simpa [thomGeneratorRingHom] using hne (MvPolynomial.X idx5) (hXne idx5)
  · intro a b hab
    have hq : thomGeneratorRingHom (MvPolynomial.C a * MvPolynomial.X idx4 +
        MvPolynomial.C b * MvPolynomial.X idx2 ^ 2) = 0 := by
      simpa [thomGeneratorRingHom, Algebra.smul_def, thomGenerator_idx4, thomGenerator_idx2, sq] using hab
    have hpoly : MvPolynomial.C a * MvPolynomial.X idx4 + MvPolynomial.C b * MvPolynomial.X idx2 ^ 2 = 0 :=
      thomGeneratorRingHom_injective (hq.trans (map_zero _).symm)
    have ha := congrArg (MvPolynomial.coeff (Finsupp.single idx4 1)) hpoly
    have hb := congrArg (MvPolynomial.coeff (Finsupp.single idx2 2)) hpoly
    have hneq : Finsupp.single idx2 2 ≠ Finsupp.single idx4 1 := fun h => by
      have := congrArg (fun u : ThomGenIdx →₀ ℕ => u idx4) h
      simp [idx2, idx4] at this
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero,
      ↓reduceIte, if_neg hneq, if_neg hneq.symm, mul_one, mul_zero, add_zero, zero_add] at ha hb
    exact ⟨ha, hb⟩

end SymmetryPhysics.Topology.GeometricBordism.ThomGenerators
