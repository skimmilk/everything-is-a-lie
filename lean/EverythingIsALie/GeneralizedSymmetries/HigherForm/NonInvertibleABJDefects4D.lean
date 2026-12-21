/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.GeneralizedSymmetries.HigherForm.ABJFusionAndDecoupling4D

/-!
# General 4D Non-Invertible ABJ Axial Symmetry Defects `𝒟_{p/N}`

Formalizes general 4D non-invertible ABJ rational axial symmetry defects `𝒟_{p/N}` for all
rational angles `p / N ∈ ℚ / ℤ` (`gcd(|p|, N) = 1`, `N ≥ 1`), building on
`AbelianTQFTCondensation.lean`, `EvenOrderAbelianTQFT.lean`, and `ABJFusionAndDecoupling4D.lean`:

1. **CRT Braided-TQFT Factorization (`gcd(N₁, N₂) = 1`):** Explicit isomorphism
   `abjCRTEquiv : ZMod N₁ × ZMod N₂ ≃+ ZMod (N₁ * N₂)` mapping `(1, 1) ↦ 1`, preserving mutual
   braiding (`tqftBraiding`) and modular `S`-matrices for `P = p₁ N₂ + p₂ N₁`, and preserving
   bosonic topological spin (`unifiedTheta`) and quadratic Gauss sums (`unifiedGaussSum`) across
   all parities via `crtBosonicLevel`.
2. **Same-Denominator & Conjugate Fusion Specializations:** Instantiates the general orthogonal
   Witt/gauging reduction for `𝒟_{p₁/N} × 𝒟_{p₂/N}` (decoupling `𝒞_g` and `𝒜^{M, p₁ p₂ q}`,
   leaving `𝒟_{q/M}`) and conjugate fusion `𝒟_{p/N} × 𝒟_{-p/N} = 𝒞_N` (`K = Δ_N`).
3. **3D Condensation Defects `𝒞_N(M₃)`:** Exact 3D condensation operators over `H₁(M₃; ℤ_N)` for
   closed oriented 3-manifolds (`S³`, `S¹ × S²`, lens spaces `L(k; 1)`, `T³`) obeying `𝒞_1 = 1`,
   `𝒞_M 𝒞_N = 𝒵_{gcd(M,N)}(M₃) 𝒞_{lcm(M,N)}`, and coprime multiplicativity `𝒞_M 𝒞_N = 𝒞_{M N}`.
4. **Action on 4D 't Hooft Lines `H_m`:** Fractional Witten-effect phase `exp(2π i p m / N)` and
   exact invertibility dichotomy (`N ∣ m` iff integer electric charge iff trivial TQFT braiding).
5. **Concrete Benchmarks & Master Theorem:** Verified witnesses for `1/2`, `1/3`, `1/2 + 1/3 = 5/6`,
   `1/3 + 1/5 = 8/15`, `1/4 + 1/4 = 1/2`, `1/6 + 1/6 = 1/3`, and `noninvertible_abj_defects_4d_master`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.ABJDefects4D

open EverythingIsALie.Gauge EverythingIsALie.TQFT.AbelianTQFT
open EverythingIsALie.TQFT.EvenAbelianTQFT
open scoped Matrix

/-! ### 1. CRT Braided-TQFT Factorization (`gcd(N₁, N₂) = 1`) -/

/-- Canonical CRT additive equivalence `ZMod N₁ × ZMod N₂ ≃+ ZMod (N₁ * N₂)` mapping `(1, 1) ↦ 1`. -/
def abjCRTEquiv {N₁ N₂ : ℕ} (hcop : Nat.Coprime N₁ N₂) : (ZMod N₁ × ZMod N₂) ≃+ ZMod (N₁ * N₂) :=
  (ZMod.chineseRemainder hcop).symm.toAddEquiv
theorem abjCRTEquiv_one_one {N₁ N₂ : ℕ} (hcop : Nat.Coprime N₁ N₂) : abjCRTEquiv hcop (1, 1) = 1 :=
  (ZMod.chineseRemainder hcop).symm.map_one
private lemma abjCRTEquiv_val_casts {N₁ N₂ : ℕ} [NeZero (N₁ * N₂)] (hcop : Nat.Coprime N₁ N₂) (a₁ : ZMod N₁) (a₂ : ZMod N₂) :
    ((((abjCRTEquiv hcop (a₁, a₂)).val : ℤ) : ZMod N₁) = a₁) ∧ ((((abjCRTEquiv hcop (a₁, a₂)).val : ℤ) : ZMod N₂) = a₂) := by
  set x := abjCRTEquiv hcop (a₁, a₂)
  have h : ZMod.chineseRemainder hcop (((x.val : ℕ) : ZMod (N₁ * N₂))) = ((x.val : ZMod N₁), (x.val : ZMod N₂)) := by rw [map_natCast]; rfl
  rw [ZMod.natCast_zmod_val] at h; change ZMod.chineseRemainder hcop ((ZMod.chineseRemainder hcop).symm (a₁, a₂)) = _ at h
  rw [(ZMod.chineseRemainder hcop).apply_symm_apply] at h
  exact ⟨by simpa [Int.cast_natCast] using (congrArg Prod.fst h).symm, by simpa [Int.cast_natCast] using (congrArg Prod.snd h).symm⟩
/-- Coprimality of the combined CRT anomaly level `p₁ N₂ + p₂ N₁` with `N₁ N₂`. -/
theorem crtLevel_coprime {N₁ N₂ : ℕ} {p₁ p₂ : ℤ} (hcopN : Nat.Coprime N₁ N₂)
    (hcop₁ : Nat.Coprime p₁.natAbs N₁) (hcop₂ : Nat.Coprime p₂.natAbs N₂) :
    Nat.Coprime (p₁ * (N₂ : ℤ) + p₂ * (N₁ : ℤ)).natAbs (N₁ * N₂) := by
  have hside : ∀ {A B : ℕ} {r s : ℤ}, Nat.Coprime A B → Nat.Coprime r.natAbs A → Nat.Coprime (r * (B : ℤ) + s * (A : ℤ)).natAbs A :=
    fun {A B r s} hAB hrA => by
      rw [Nat.coprime_iff_gcd_eq_one]; set d := Nat.gcd (r * (B : ℤ) + s * (A : ℤ)).natAbs A; have hdA : d ∣ A := Nat.gcd_dvd_right _ A
      have hdrB : d ∣ r.natAbs * B := by
        have : (d : ℤ) ∣ r * (B : ℤ) := by simpa using dvd_sub (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ A)) (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hdA) s)
        simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp this
      exact Nat.dvd_one.mp (hrA.gcd_eq_one ▸ Nat.dvd_gcd ((hAB.coprime_dvd_left hdA).dvd_of_dvd_mul_right hdrB) hdA)
  exact Nat.Coprime.mul_right (hside hcopN hcop₁) (by simpa [add_comm] using hside hcopN.symm hcop₂)
/-- **Exact CRT Braiding Preservation:** `B_{N₁, p₁}(a₁, b₁) B_{N₂, p₂}(a₂, b₂) = B_{N₁ N₂, p₁ N₂ + p₂ N₁}(φ(a₁, a₂), φ(b₁, b₂))`. -/
theorem abjCRTEquiv_preserves_braiding {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    (hcop : Nat.Coprime N₁ N₂) (p₁ p₂ : ℤ) (a₁ b₁ : ZMod N₁) (a₂ b₂ : ZMod N₂) :
    tqftBraiding N₁ p₁ a₁ b₁ * tqftBraiding N₂ p₂ a₂ b₂ =
      tqftBraiding (N₁ * N₂) (p₁ * (N₂ : ℤ) + p₂ * (N₁ : ℤ)) (abjCRTEquiv hcop (a₁, a₂)) (abjCRTEquiv hcop (b₁, b₂)) := by
  have : NeZero N₁ := ⟨by omega⟩; have : NeZero N₂ := ⟨by omega⟩
  have hN12 : 1 ≤ N₁ * N₂ := by nlinarith
  have : NeZero (N₁ * N₂) := ⟨by omega⟩
  set u : ℕ := (abjCRTEquiv hcop (a₁, a₂)).val; set v : ℕ := (abjCRTEquiv hcop (b₁, b₂)).val
  rcases abjCRTEquiv_val_casts hcop a₁ a₂ with ⟨hx1, hx2⟩; rcases abjCRTEquiv_val_casts hcop b₁ b₂ with ⟨hy1, hy2⟩
  have hx1' : ((u : ℤ) : ZMod N₁) = a₁ := hx1; have hx2' : ((u : ℤ) : ZMod N₂) = a₂ := hx2
  have hy1' : ((v : ℤ) : ZMod N₁) = b₁ := hy1; have hy2' : ((v : ℤ) : ZMod N₂) = b₂ := hy2
  rw [show abjCRTEquiv hcop (a₁, a₂) = ((u : ℤ) : ZMod (N₁ * N₂)) by simp [u],
    show abjCRTEquiv hcop (b₁, b₂) = ((v : ℤ) : ZMod (N₁ * N₂)) by simp [v],
    ← hx1', ← hx2', ← hy1', ← hy2', tqftBraiding_intCast hN₁, tqftBraiding_intCast hN₂, tqftBraiding_intCast hN12, ← Complex.exp_add]
  congr 1; push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : N₁ ≠ 0), Nat.cast_ne_zero.mpr (by omega : N₂ ≠ 0)]
/-- **Exact CRT Modular `S`-Matrix Factorization:** `S_{N₁ N₂, P}(φ(a), φ(b)) = S_{N₁, p₁}(a₁, b₁) S_{N₂, p₂}(a₂, b₂)`. -/
theorem abjCRTEquiv_preserves_sMatrix {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    (hcop : Nat.Coprime N₁ N₂) (p₁ p₂ : ℤ) (a b : ZMod N₁ × ZMod N₂) :
    sMatrix (N₁ * N₂) (p₁ * (N₂ : ℤ) + p₂ * (N₁ : ℤ)) (abjCRTEquiv hcop a) (abjCRTEquiv hcop b) = sMatrix N₁ p₁ a.1 b.1 * sMatrix N₂ p₂ a.2 b.2 := by
  unfold sMatrix; simp only [Matrix.of_apply]
  rw [← abjCRTEquiv_preserves_braiding hN₁ hN₂ hcop p₁ p₂ a.1 b.1 a.2 b.2, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg N₁), Complex.ofReal_mul, mul_inv]; ring

/-- Canonical bosonic combined level `bosonicLevel N₁ p₁ * N₂ + bosonicLevel N₂ p₂ * N₁`. -/
def crtBosonicLevel (N₁ : ℕ) (p₁ : ℤ) (N₂ : ℕ) (p₂ : ℤ) : ℤ :=
  bosonicLevel N₁ p₁ * (N₂ : ℤ) + bosonicLevel N₂ p₂ * (N₁ : ℤ)

theorem crtBosonicLevel_even_prod (N₁ N₂ : ℕ) (p₁ p₂ : ℤ) :
    Even (((N₁ * N₂ : ℕ) : ℤ) * crtBosonicLevel N₁ p₁ N₂ p₂) := by
  rcases bosonicLevel_even_prod N₁ p₁ with ⟨s₁, hs₁⟩
  rcases bosonicLevel_even_prod N₂ p₂ with ⟨s₂, hs₂⟩
  exact ⟨s₁ * ((N₂ : ℤ) ^ 2) + s₂ * ((N₁ : ℤ) ^ 2), by
    unfold crtBosonicLevel; push_cast; linear_combination ((N₂ : ℤ) ^ 2) * hs₁ + ((N₁ : ℤ) ^ 2) * hs₂⟩

/-- **Exact All-Parity CRT Bosonic Spin Preservation:**
`unifiedTheta N₁ p₁ a₁ * unifiedTheta N₂ p₂ a₂ = unifiedTheta (N₁ N₂) (crtBosonicLevel ...) (φ(a₁, a₂))`. -/
theorem abjCRTEquiv_preserves_unifiedTheta {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    (hcop : Nat.Coprime N₁ N₂) (p₁ p₂ : ℤ) (a₁ : ZMod N₁) (a₂ : ZMod N₂) :
    unifiedTheta N₁ p₁ a₁ * unifiedTheta N₂ p₂ a₂ =
      unifiedTheta (N₁ * N₂) (crtBosonicLevel N₁ p₁ N₂ p₂) (abjCRTEquiv hcop (a₁, a₂)) := by
  have : NeZero N₁ := ⟨by omega⟩; have : NeZero N₂ := ⟨by omega⟩
  have hN12 : 1 ≤ N₁ * N₂ := by nlinarith
  have : NeZero (N₁ * N₂) := ⟨by omega⟩
  set u : ℕ := (abjCRTEquiv hcop (a₁, a₂)).val
  rcases abjCRTEquiv_val_casts hcop a₁ a₂ with ⟨hx1, hx2⟩
  have hx1' : ((u : ℤ) : ZMod N₁) = a₁ := hx1; have hx2' : ((u : ℤ) : ZMod N₂) = a₂ := hx2
  have hxr : abjCRTEquiv hcop (a₁, a₂) = ((u : ℤ) : ZMod (N₁ * N₂)) := by simp [u]
  rw [hxr, ← hx1', ← hx2', unifiedTheta_intCast_eq_exp hN₁, unifiedTheta_intCast_eq_exp hN₂,
    unifiedTheta_intCast_eq_exp hN12, bosonicLevel_eq_self_of_even_prod (crtBosonicLevel_even_prod N₁ N₂ p₁ p₂),
    ← Complex.exp_add]
  have h1 : (N₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (N₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1; unfold crtBosonicLevel; push_cast; field_simp [h1, h2]

/-- **Exact CRT Quadratic Gauss-Sum Multiplicativity:**
`G(N₁ N₂, crtBosonicLevel N₁ p₁ N₂ p₂) = G(N₁, p₁) * G(N₂, p₂)`. -/
theorem unifiedGaussSum_crt_mul {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hcop : Nat.Coprime N₁ N₂) (p₁ p₂ : ℤ) :
    have : NeZero (N₁ * N₂) := ⟨mul_ne_zero (NeZero.ne N₁) (NeZero.ne N₂)⟩
    unifiedGaussSum (N₁ * N₂) (crtBosonicLevel N₁ p₁ N₂ p₂) =
      unifiedGaussSum N₁ p₁ * unifiedGaussSum N₂ p₂ := by
  dsimp only
  have hN₁ : 1 ≤ N₁ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have hN₂ : 1 ≤ N₂ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₂)
  have : NeZero (N₁ * N₂) := ⟨mul_ne_zero (NeZero.ne N₁) (NeZero.ne N₂)⟩
  unfold unifiedGaussSum
  rw [← Fintype.sum_equiv (abjCRTEquiv hcop).toEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
    (abjCRTEquiv_preserves_unifiedTheta hN₁ hN₂ hcop p₁ p₂ a₁ a₂).symm

/-- Direct CRT spin & Gauss-sum multiplicativity with unshifted level `p₁ N₂ + p₂ N₁` whenever
both inputs are bosonic (`Even (N₁ p₁) ∧ Even (N₂ p₂)`), or whenever both `N₁, N₂` are odd. -/
theorem unifiedGaussSum_crt_mul_direct {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hcop : Nat.Coprime N₁ N₂) (p₁ p₂ : ℤ)
    (hpar : ((Even N₁ ∨ Even p₁) ∧ (Even N₂ ∨ Even p₂)) ∨ (Odd N₁ ∧ Odd N₂)) :
    have : NeZero (N₁ * N₂) := ⟨mul_ne_zero (NeZero.ne N₁) (NeZero.ne N₂)⟩
    (∀ a₁ a₂, unifiedTheta N₁ p₁ a₁ * unifiedTheta N₂ p₂ a₂ =
      unifiedTheta (N₁ * N₂) (p₁ * (N₂ : ℤ) + p₂ * (N₁ : ℤ)) (abjCRTEquiv hcop (a₁, a₂))) ∧
    unifiedGaussSum (N₁ * N₂) (p₁ * (N₂ : ℤ) + p₂ * (N₁ : ℤ)) =
      unifiedGaussSum N₁ p₁ * unifiedGaussSum N₂ p₂ := by
  dsimp only
  have hN₁ : 1 ≤ N₁ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have hN₂ : 1 ≤ N₂ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₂)
  have : NeZero (N₁ * N₂) := ⟨mul_ne_zero (NeZero.ne N₁) (NeZero.ne N₂)⟩
  have hθeq : ∀ x : ZMod (N₁ * N₂),
      unifiedTheta (N₁ * N₂) (crtBosonicLevel N₁ p₁ N₂ p₂) x =
        unifiedTheta (N₁ * N₂) (p₁ * (N₂ : ℤ) + p₂ * (N₁ : ℤ)) x := fun x => by
    rcases hpar with ⟨h1, h2⟩ | ⟨ho1, ho2⟩
    · simp [crtBosonicLevel, bosonicLevel, h1, h2]
    · simp only [unifiedTheta, Nat.not_even_iff_odd.mpr (ho1.mul ho2), ite_false, tqftHalfSpin]
      have hcast : (crtBosonicLevel N₁ p₁ N₂ p₂ : ZMod (N₁ * N₂)) =
          ((p₁ * (N₂ : ℤ) + p₂ * (N₁ : ℤ) : ℤ) : ZMod (N₁ * N₂)) := by
        rw [← sub_eq_zero, ← Int.cast_sub]
        have h1 : (bosonicLevel N₁ p₁ - p₁) * (N₂ : ℤ) = 0 ∨
            (bosonicLevel N₁ p₁ - p₁) * (N₂ : ℤ) = ((N₁ * N₂ : ℕ) : ℤ) := by
          unfold bosonicLevel; split_ifs <;> [left; right] <;> push_cast <;> ring
        have h2 : (bosonicLevel N₂ p₂ - p₂) * (N₁ : ℤ) = 0 ∨
            (bosonicLevel N₂ p₂ - p₂) * (N₁ : ℤ) = ((N₁ * N₂ : ℕ) : ℤ) := by
          unfold bosonicLevel; split_ifs <;> [left; right] <;> push_cast <;> ring
        rw [show crtBosonicLevel N₁ p₁ N₂ p₂ - (p₁ * (N₂ : ℤ) + p₂ * (N₁ : ℤ)) =
          (bosonicLevel N₁ p₁ - p₁) * (N₂ : ℤ) + (bosonicLevel N₂ p₂ - p₂) * (N₁ : ℤ) by unfold crtBosonicLevel; ring,
          Int.cast_add]
        rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2' <;>
          (rw [h1', h2']; simp only [Int.cast_zero, Int.cast_natCast, ZMod.natCast_self, add_zero])
      rw [hcast]
  refine ⟨fun a₁ a₂ => (abjCRTEquiv_preserves_unifiedTheta hN₁ hN₂ hcop p₁ p₂ a₁ a₂).trans (hθeq _), ?_⟩
  rw [← unifiedGaussSum_crt_mul hcop p₁ p₂]; exact Finset.sum_congr rfl fun x _ => (hθeq x).symm

/-! ### 2. Same-Denominator & Conjugate Fusion Specializations -/

/-- **Same-Denominator Fusion (`𝒟_{p₁/N} × 𝒟_{p₂/N}`):**
For `g = gcd(|p₁ + p₂|, N)`, `M = N / g`, `q = (p₁ + p₂) / g`, `K = ⟨(M, M)⟩` has order `g`,
`K⊥ / K ≃+ 𝒜^{M, q} ⊠ 𝒜^{M, p₁ p₂ q}`, and `K` is bosonic iff `Odd N ∨ Even (q * M)`. -/
theorem same_denom_abj_fusion_reduction {N : ℕ} (hN : 1 ≤ N) {p₁ p₂ : ℤ}
    (hcop₁ : Nat.Coprime p₁.natAbs N) (hcop₂ : Nat.Coprime p₂.natAbs N) :
    let g := Nat.gcd (p₁ + p₂).natAbs N; let M := N / g; let q := (p₁ + p₂) / (g : ℤ)
    let K := fusionCondSubgroup N N p₁ p₂; let Kp := fusionCommutant hN hN p₁ p₂
    fusionCancel N N p₁ p₂ = g ∧ fusionOrder N N p₁ p₂ = M ∧
    fusionNum N N p₁ p₂ = q ∧ fusionDecOrder N N p₁ p₂ = M ∧
    Nat.card K = g ∧ Nat.card Kp = N * M ∧
    Nonempty ((ZMod M × ZMod M) ≃+ (Kp ⧸ K.addSubgroupOf Kp)) ∧
    (∀ a b a' b' : ℤ,
      stackedBraiding2 N N p₁ p₂
        (a • ((1 : ZMod N), (1 : ZMod N)) + b • ((p₂ : ZMod N), (-(p₁ : ZMod N))))
        (a' • ((1 : ZMod N), (1 : ZMod N)) + b' • ((p₂ : ZMod N), (-(p₁ : ZMod N)))) =
      tqftBraiding M q (a : ZMod M) (a' : ZMod M) * tqftBraiding M (p₁ * p₂ * q) (b : ZMod M) (b' : ZMod M)) ∧
    ((∀ y ∈ K, stackedTheta2 N N p₁ p₂ y = 1) ↔ Odd N ∨ Even (q * (M : ℤ))) := by
  intro g M q K Kp
  have hNN : N / N = 1 := Nat.div_self (by omega)
  have hc_eq : fusionCancel N N p₁ p₂ = g := by simp [fusionCancel, Nat.gcd_self, hNN, Nat.lcm_self, g]
  have hM_eq : fusionOrder N N p₁ p₂ = M := by simp [fusionOrder, hc_eq, Nat.lcm_self, M]
  have hq_eq : fusionNum N N p₁ p₂ = q := by simp [fusionNum, hc_eq, Nat.gcd_self, hNN, q]
  have hd_eq : fusionDecOrder N N p₁ p₂ = M := by simp [fusionDecOrder, hc_eq, Nat.gcd_self, M]
  have hv_eq : fusionDecGen N N p₁ p₂ = ((p₂ : ZMod N), (-(p₁ : ZMod N))) := by simp [fusionDecGen, Nat.gcd_self, hNN]
  have hred := general_abj_fusion_braiding_reduction hN hN hcop₁ hcop₂
  have hspin := general_abj_fusion_spin_reduction hN hN hcop₁ hcop₂
  have hN_mul : N * N / g = N * M := by
    calc N * N / g = N * (g * M) / g := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ N)]
      _ = (N * M) * g / g := by ring_nf
      _ = N * M := Nat.mul_div_cancel _ (Nat.gcd_pos_of_pos_right _ (by omega))
  have hpar : Even (fusionBosonicNum N N p₁ p₂ * (M : ℤ)) ↔ Odd N ∨ Even (q * (M : ℤ)) := by
    by_cases hevN : Even N
    · have hqB : fusionBosonicNum N N p₁ p₂ = q := by simp [fusionBosonicNum, bosonicLevel, hevN, Nat.gcd_self, hNN, hc_eq, q]
      simp [hqB, Nat.not_odd_iff_even.mpr hevN]
    · have hoddN : Odd N := Nat.not_even_iff_odd.mp hevN
      have hoddg : Odd g := hoddN.of_dvd_nat (Nat.gcd_dvd_right _ N)
      have hev_p1 : Even (bosonicLevel N p₁) := (Int.even_mul.mp (bosonicLevel_even_prod N p₁)).resolve_left (fun h => hevN (int_even_natCast_iff.mp h))
      have hev_p2 : Even (bosonicLevel N p₂) := (Int.even_mul.mp (bosonicLevel_even_prod N p₂)).resolve_left (fun h => hevN (int_even_natCast_iff.mp h))
      have hcqB : (g : ℤ) * fusionBosonicNum N N p₁ p₂ = bosonicLevel N p₁ + bosonicLevel N p₂ := by
        unfold fusionBosonicNum; simp only [Nat.gcd_self, hNN, hc_eq, Nat.cast_one, mul_one]
        apply Int.mul_ediv_cancel'
        have hd : ∀ r : ℤ, (g : ℤ) ∣ (bosonicLevel N r - r) := fun r => by
          unfold bosonicLevel; split_ifs; · simp
          · simpa using Int.ofNat_dvd.mpr (Nat.gcd_dvd_right (p₁ + p₂).natAbs N)
        rw [show bosonicLevel N p₁ + bosonicLevel N p₂ = (p₁ + p₂) + (bosonicLevel N p₁ - p₁) + (bosonicLevel N p₂ - p₂) by ring]
        exact dvd_add (dvd_add (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ N)) (hd p₁)) (hd p₂)
      have hev_qB : Even (fusionBosonicNum N N p₁ p₂) :=
        (Int.even_mul.mp (hcqB.symm ▸ hev_p1.add hev_p2)).resolve_left (Int.not_even_iff_odd.mpr (int_odd_natCast_iff.mpr hoddg))
      exact ⟨fun _ => Or.inl hoddN, fun _ => hev_qB.mul_right _⟩
  rcases hred.2.2.2.2.2 with ⟨e, _, hbr⟩
  let e1 : ZMod M ≃+ ZMod (fusionOrder N N p₁ p₂) := by rw [hM_eq]
  let e2 : ZMod M ≃+ ZMod (fusionDecOrder N N p₁ p₂) := by rw [hd_eq]
  refine ⟨hc_eq, hM_eq, hq_eq, hd_eq, hc_eq ▸ hred.1, by rw [← hN_mul, ← hc_eq]; exact hred.2.2.2.2.1,
    ⟨(e1.prodCongr e2).trans e⟩, fun a b a' b' => ?_, by simpa [hM_eq, hpar] using hspin.1⟩
  have hbr' := hbr a b a' b'; rw [hv_eq, hM_eq, hq_eq, hd_eq] at hbr'; exact hbr'

/-- **Conjugate Fusion (`𝒟_{p/N} × 𝒟_{-p/N} = 𝒞_N`):**
The diagonal subgroup `Δ_N = {(a, a)}` equals `K = K⊥`, is a maximal bosonic Lagrangian subgroup
of order `N`, and condenses `𝒜^{N, p} ⊠ 𝒜^{N, -p}` cleanly to pure `𝒞_N`. -/
theorem conjugate_abj_fusion_pure_condensation {N : ℕ} [NeZero N] {p : ℤ}
    (hcop : Nat.Coprime p.natAbs N) :
    have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    fusionCancel N N p (-p) = N ∧ fusionOrder N N p (-p) = 1 ∧
    fusionCondSubgroup N N p (-p) = diagonalSubgroup N ∧
    fusionCommutant hN hN p (-p) = diagonalSubgroup N ∧
    (∀ x ∈ diagonalSubgroup N, unifiedStackedSpin N p x = 1) ∧
    (∀ x ∈ diagonalSubgroup N, ∀ y ∈ diagonalSubgroup N, stackedBraiding N p x y = 1) ∧
    Nat.card (diagonalSubgroup N) = N := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hNN : N / N = 1 := Nat.div_self (by omega)
  have hc : fusionCancel N N p (-p) = N := by simp [fusionCancel, Nat.gcd_self, hNN, Nat.lcm_self]
  have hM : fusionOrder N N p (-p) = 1 := by simp [fusionOrder, hc, Nat.lcm_self, hNN]
  have hK : fusionCondSubgroup N N p (-p) = diagonalSubgroup N := by
    ext ⟨a, b⟩; constructor
    · rintro ⟨k, hk⟩
      have h1 : (k : ZMod N) * (1 : ZMod N) = a := by simpa [hM, zsmul_eq_mul] using congrArg Prod.fst hk
      have h2 : (k : ZMod N) * (1 : ZMod N) = b := by simpa [hM, zsmul_eq_mul] using congrArg Prod.snd hk
      change a = b; rw [← h1, ← h2]
    · intro hab; change a = b at hab; refine ⟨(a.val : ℤ), ?_⟩; apply Prod.ext <;> simp [hM, zsmul_eq_mul, hab]
  have hlag := unified_diagonalSubgroup_isMaximalBosonicLagrangian (M := N) hcop
  have hKp : fusionCommutant hN hN p (-p) = diagonalSubgroup N := by
    ext x; change (∀ y ∈ fusionCondSubgroup N N p (-p), stackedBraiding2 N N p (-p) x y = 1) ↔ _
    rw [hK]; exact hlag.2.2.1 x
  exact ⟨hc, hM, hK, hKp, hlag.1, fun x hx y hy => (hlag.2.2.1 x).mpr hx y hy, hlag.2.1⟩

/-! ### 3. 3D Condensation Defects `𝒞_N(M₃)` on Closed Oriented 3-Manifolds -/

/-- First homology invariant `H₁(M₃; ℤ) ≅ ℤ^{b₁} ⊕ ℤ_{tor}` of a closed connected oriented 3-manifold. -/
structure Closed3ManifoldHomology where
  b1 : ℕ
  tor : ℕ
  htor : 1 ≤ tor
def manifoldS3 : Closed3ManifoldHomology := ⟨0, 1, by omega⟩
def manifoldS1xS2 : Closed3ManifoldHomology := ⟨1, 1, by omega⟩
def manifoldLens (k : ℕ) (hk : 1 ≤ k) : Closed3ManifoldHomology := ⟨0, k, hk⟩
def manifoldT3 : Closed3ManifoldHomology := ⟨3, 1, by omega⟩
abbrev H1ZMod (M3 : Closed3ManifoldHomology) (N : ℕ) := (Fin M3.b1 → ZMod N) × ZMod (Nat.gcd M3.tor N)
def h1Card (M3 : Closed3ManifoldHomology) (N : ℕ) : ℕ := N ^ M3.b1 * Nat.gcd M3.tor N
theorem h1Card_eq_fintype_card (M3 : Closed3ManifoldHomology) (N : ℕ) [NeZero N] :
    have : NeZero (Nat.gcd M3.tor N) := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne N)))⟩
    Fintype.card (H1ZMod M3 N) = h1Card M3 N := by
  dsimp only; have : NeZero (Nat.gcd M3.tor N) := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne N)))⟩
  simp [H1ZMod, h1Card, ZMod.card]
/-- 3D `ℤ_N` gauge-theory normalization `𝒵_N(M₃) = |H₁(M₃; ℤ_N)| / N`. -/
noncomputable def condNorm (N : ℕ) (M3 : Closed3ManifoldHomology) : ℂ := (h1Card M3 N : ℂ) / (N : ℂ)

/-- Exact 3D condensation defect operator `𝒞_N(M₃; Φ) = (1/N) ∑_{γ ∈ H₁(M₃; ℤ_N)} η_N(γ; Φ)`. -/
noncomputable def condensationOp (N : ℕ) [NeZero N] (M3 : Closed3ManifoldHomology)
    (Φ : (Fin M3.b1 → ℤ) × ℤ) : ℂ :=
  have : NeZero (Nat.gcd M3.tor N) := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne N)))⟩
  (1 / (N : ℂ)) * ∑ γ : H1ZMod M3 N,
    (∏ i : Fin M3.b1, zmodPhase N (γ.1 i * (Φ.1 i : ZMod N))) *
    zmodPhase (Nat.gcd M3.tor N) (γ.2 * (Φ.2 : ZMod (Nat.gcd M3.tor N)))

/-- Exact evaluation of `𝒞_N(M₃; Φ)`: `𝒵_N(M₃)` if `N ∣ Φ₁` and `gcd(tor, N) ∣ Φ₂`, else `0`. -/
theorem condensationOp_eq_ite {N : ℕ} [NeZero N] (M3 : Closed3ManifoldHomology)
    (Φ : (Fin M3.b1 → ℤ) × ℤ) :
    condensationOp N M3 Φ =
      if (∀ i : Fin M3.b1, (N : ℤ) ∣ Φ.1 i) ∧ ((Nat.gcd M3.tor N : ℤ) ∣ Φ.2) then condNorm N M3 else 0 := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hg : 1 ≤ Nat.gcd M3.tor N := Nat.gcd_pos_of_pos_right _ (by omega)
  have : NeZero (Nat.gcd M3.tor N) := ⟨by omega⟩
  have hsum_single : ∀ {K : ℕ} [NeZero K] (hK : 1 ≤ K) (z : ℤ),
      ∑ a : ZMod K, zmodPhase K (a * (z : ZMod K)) = if (K : ℤ) ∣ z then (K : ℂ) else 0 := fun {K} _ hK z => by
    have h := bicharacter_sum_eq (zmodBicharacter_spec hK) (z : ZMod K); rw [ZMod.card] at h
    have heq : (∑ a : ZMod K, zmodPhase K (a * (z : ZMod K))) = ∑ a : ZMod K, zmodBicharacter K (z : ZMod K) a :=
      Finset.sum_congr rfl fun a _ => by unfold zmodBicharacter; rw [mul_comm]
    rw [heq, h]; by_cases hd : (K : ℤ) ∣ z
    · simp [hd, (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).mpr hd]
    · simp [hd, mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).mp hd]
  have hsum1 : ∑ f : Fin M3.b1 → ZMod N, ∏ i : Fin M3.b1, zmodPhase N (f i * (Φ.1 i : ZMod N)) =
      if ∀ i : Fin M3.b1, (N : ℤ) ∣ Φ.1 i then ((N ^ M3.b1 : ℕ) : ℂ) else 0 := by
    rw [← Fintype.prod_sum (fun i a => zmodPhase N (a * (Φ.1 i : ZMod N)))]
    simp_rw [hsum_single hN]
    by_cases hall : ∀ i : Fin M3.b1, (N : ℤ) ∣ Φ.1 i
    · simp [hall]
    · simp only [hall, ite_false]; push Not at hall; rcases hall with ⟨i₀, hi₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  unfold condensationOp; dsimp only
  rw [Fintype.sum_prod_type]; dsimp only
  rw [← Finset.sum_mul_sum, hsum1, hsum_single hg]
  by_cases h1 : ∀ i : Fin M3.b1, (N : ℤ) ∣ Φ.1 i <;> by_cases h2 : (Nat.gcd M3.tor N : ℤ) ∣ Φ.2
  · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]; unfold condNorm h1Card; push_cast; ring
  · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]; simp
  · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 h.1)]; simp
  · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.1)]; simp

private lemma lcm_gcd_distrib {k M N : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    Nat.lcm (Nat.gcd k M) (Nat.gcd k N) = Nat.gcd k (Nat.lcm M N) := by
  have h1 : Nat.lcm (Nat.gcd k M) (Nat.gcd k N) ≠ 0 :=
    Nat.lcm_ne_zero (Nat.ne_of_gt (Nat.gcd_pos_of_pos_left M (by omega))) (Nat.ne_of_gt (Nat.gcd_pos_of_pos_left N (by omega)))
  have h2 : Nat.gcd k (Nat.lcm M N) ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (by omega))
  apply Nat.eq_of_factorization_eq h1 h2; intro p
  rw [Nat.factorization_lcm (Nat.ne_of_gt (Nat.gcd_pos_of_pos_left M (by omega))) (Nat.ne_of_gt (Nat.gcd_pos_of_pos_left N (by omega))),
    Nat.factorization_gcd (by omega) (by omega), Nat.factorization_gcd (by omega) (by omega),
    Nat.factorization_gcd (by omega) (Nat.lcm_ne_zero (by omega) (by omega)), Nat.factorization_lcm (by omega) (by omega)]
  simp only [Finsupp.sup_apply, Finsupp.inf_apply]; omega

private lemma gcd_mul_gcd_eq {k M N : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    Nat.gcd k M * Nat.gcd k N = Nat.gcd k (Nat.gcd M N) * Nat.gcd k (Nat.lcm M N) := by
  have hg : Nat.gcd (Nat.gcd k M) (Nat.gcd k N) = Nat.gcd k (Nat.gcd M N) := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
    · exact Nat.dvd_gcd (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
  rw [← hg, ← lcm_gcd_distrib hk hM hN, Nat.gcd_mul_lcm]

theorem condNorm_one (M3 : Closed3ManifoldHomology) : condNorm 1 M3 = 1 := by simp [condNorm, h1Card]

theorem condensationOp_one (M3 : Closed3ManifoldHomology) (Φ : (Fin M3.b1 → ℤ) × ℤ) :
    condensationOp 1 M3 Φ = 1 := by rw [condensationOp_eq_ite]; simp [condNorm_one]

theorem condNorm_mul_general {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (M3 : Closed3ManifoldHomology) :
    condNorm M M3 * condNorm N M3 = condNorm (Nat.gcd M N) M3 * condNorm (Nat.lcm M N) M3 := by
  unfold condNorm h1Card
  have h1 : (M * N : ℕ) = Nat.gcd M N * Nat.lcm M N := (Nat.gcd_mul_lcm M N).symm
  have hpow : (M ^ M3.b1 * N ^ M3.b1 : ℕ) = Nat.gcd M N ^ M3.b1 * Nat.lcm M N ^ M3.b1 := by rw [← mul_pow, ← mul_pow, h1]
  have hnum : ((M ^ M3.b1 * Nat.gcd M3.tor M : ℕ) : ℂ) * ((N ^ M3.b1 * Nat.gcd M3.tor N : ℕ) : ℂ) =
      ((Nat.gcd M N ^ M3.b1 * Nat.gcd M3.tor (Nat.gcd M N) : ℕ) : ℂ) *
      ((Nat.lcm M N ^ M3.b1 * Nat.gcd M3.tor (Nat.lcm M N) : ℕ) : ℂ) := by
    exact_mod_cast (by calc (M ^ M3.b1 * Nat.gcd M3.tor M) * (N ^ M3.b1 * Nat.gcd M3.tor N)
        = (M ^ M3.b1 * N ^ M3.b1) * (Nat.gcd M3.tor M * Nat.gcd M3.tor N) := by ring
      _ = (Nat.gcd M N ^ M3.b1 * Nat.lcm M N ^ M3.b1) *
          (Nat.gcd M3.tor (Nat.gcd M N) * Nat.gcd M3.tor (Nat.lcm M N)) := by rw [hpow, gcd_mul_gcd_eq M3.htor hM hN]
      _ = _ := by ring)
  rw [div_mul_div_comm, div_mul_div_comm, hnum, show (M : ℂ) * (N : ℂ) = (Nat.gcd M N : ℂ) * (Nat.lcm M N : ℂ) by exact_mod_cast h1]

/-- **General 3D Condensation Defect Fusion Law:** For ALL `M, N ≥ 1`, closed 3-manifolds `M₃`,
and flux sectors `Φ`: `𝒞_M(M₃; Φ) · 𝒞_N(M₃; Φ) = 𝒵_{gcd(M, N)}(M₃) · 𝒞_{lcm(M, N)}(M₃; Φ)`. -/
theorem condensationOp_mul_general {M N : ℕ} [NeZero M] [NeZero N] (M3 : Closed3ManifoldHomology)
    (Φ : (Fin M3.b1 → ℤ) × ℤ) :
    have : NeZero (Nat.lcm M N) := ⟨Nat.lcm_ne_zero (NeZero.ne M) (NeZero.ne N)⟩
    condensationOp M M3 Φ * condensationOp N M3 Φ =
      condNorm (Nat.gcd M N) M3 * condensationOp (Nat.lcm M N) M3 Φ := by
  dsimp only
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have : NeZero (Nat.lcm M N) := ⟨Nat.lcm_ne_zero (NeZero.ne M) (NeZero.ne N)⟩
  rw [condensationOp_eq_ite, condensationOp_eq_ite, condensationOp_eq_ite]
  have hd_lcm : ∀ (a b : ℕ) (z : ℤ), ((a : ℤ) ∣ z ∧ (b : ℤ) ∣ z) ↔ ((Nat.lcm a b : ℕ) : ℤ) ∣ z := fun a b z => by
    rw [Int.ofNat_dvd_left, Int.ofNat_dvd_left, Int.ofNat_dvd_left]
    exact ⟨fun ⟨h1, h2⟩ => Nat.lcm_dvd h1 h2, fun h => ⟨dvd_trans (Nat.dvd_lcm_left a b) h, dvd_trans (Nat.dvd_lcm_right a b) h⟩⟩
  have hiff : ((∀ i, (M : ℤ) ∣ Φ.1 i) ∧ ((Nat.gcd M3.tor M : ℤ) ∣ Φ.2)) ∧
      ((∀ i, (N : ℤ) ∣ Φ.1 i) ∧ ((Nat.gcd M3.tor N : ℤ) ∣ Φ.2)) ↔
      (∀ i, ((Nat.lcm M N : ℕ) : ℤ) ∣ Φ.1 i) ∧ ((Nat.gcd M3.tor (Nat.lcm M N) : ℤ) ∣ Φ.2) := by
    rw [← lcm_gcd_distrib M3.htor hM hN]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨fun i => (hd_lcm M N _).mp ⟨h1 i, h3 i⟩, (hd_lcm _ _ _).mp ⟨h2, h4⟩⟩,
      fun ⟨h1, h2⟩ => ⟨⟨fun i => ((hd_lcm M N _).mpr (h1 i)).1, ((hd_lcm _ _ _).mpr h2).1⟩,
        ⟨fun i => ((hd_lcm M N _).mpr (h1 i)).2, ((hd_lcm _ _ _).mpr h2).2⟩⟩⟩
  by_cases h1 : (∀ i, (M : ℤ) ∣ Φ.1 i) ∧ ((Nat.gcd M3.tor M : ℤ) ∣ Φ.2) <;>
    by_cases h2 : (∀ i, (N : ℤ) ∣ Φ.1 i) ∧ ((Nat.gcd M3.tor N : ℤ) ∣ Φ.2)
  · rw [if_pos h1, if_pos h2, if_pos (hiff.mp ⟨h1, h2⟩)]; exact condNorm_mul_general hM hN M3
  · rw [if_pos h1, if_neg h2, if_neg (fun h3 => h2 (hiff.mpr h3).2)]; simp
  · rw [if_neg h1, if_pos h2, if_neg (fun h3 => h1 (hiff.mpr h3).1)]; simp
  · rw [if_neg h1, if_neg h2, if_neg (fun h3 => h1 (hiff.mpr h3).1)]; simp

/-- **Coprime Multiplicativity of 3D Condensation Defects:** `𝒞_M 𝒞_N = 𝒞_{M N}` when `gcd(M, N) = 1`. -/
theorem condensationOp_mul_coprime {M N : ℕ} [NeZero M] [NeZero N] (hcop : Nat.Coprime M N)
    (M3 : Closed3ManifoldHomology) (Φ : (Fin M3.b1 → ℤ) × ℤ) :
    have : NeZero (M * N) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne N)⟩
    condensationOp M M3 Φ * condensationOp N M3 Φ = condensationOp (M * N) M3 Φ := by
  dsimp only
  have h := condensationOp_mul_general (M := M) (N := N) M3 Φ
  dsimp only at h; rw [hcop.gcd_eq_one, condNorm_one, one_mul] at h
  simpa [hcop.lcm_eq_mul] using h

/-- Explicit `𝒵_N(M₃)` values on `S³`, `S¹ × S²`, `L(k; 1)`, `T³` and bridge to `abjCondensationAction`. -/
theorem condensation_manifold_values {N : ℕ} [NeZero N] (k : ℕ) (hk : 1 ≤ k) (m : ℤ) :
    condNorm N manifoldS3 = 1 / (N : ℂ) ∧ condNorm N manifoldS1xS2 = 1 ∧
    condNorm N (manifoldLens k hk) = (Nat.gcd k N : ℂ) / (N : ℂ) ∧ condNorm N manifoldT3 = (N : ℂ) ^ 2 ∧
    condensationOp N manifoldS1xS2 (fun _ => m, 0) = abjCondensationAction N m := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : condNorm N manifoldS1xS2 = 1 := by simp [condNorm, h1Card, manifoldS1xS2, hN0]
  refine ⟨by simp [condNorm, h1Card, manifoldS3], hN1, by simp [condNorm, h1Card, manifoldLens],
    by unfold condNorm h1Card manifoldT3; simp only [Nat.gcd_one_left, mul_one, Nat.cast_pow]; field_simp [hN0], ?_⟩
  rw [condensationOp_eq_ite, hN1, abjCondensationAction_eq_ite hN]; simp [manifoldS1xS2]

/-! ### 4. Action on 4D 't Hooft Lines `H_m` (Witten Effect & Invertibility Dichotomy) -/

/-- Fractional Witten-effect phase `exp(2π i p m / N)` induced by `𝒟_{p/N}` on a 't Hooft line `H_m`. -/
noncomputable def abjThooftPhase (p : ℤ) (N : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((p : ℂ) * (m : ℂ) / (N : ℂ)))
theorem abjThooftPhase_norm (p : ℤ) (N : ℕ) (m : ℤ) : ‖abjThooftPhase p N m‖ = 1 := by
  unfold abjThooftPhase
  rw [show 2 * Real.pi * Complex.I * ((p : ℂ) * (m : ℂ) / (N : ℂ)) =
      (((2 * Real.pi * ((p : ℝ) * (m : ℝ) / (N : ℝ)) : ℝ) : ℂ)) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
theorem abjThooftPhase_add_charge (p : ℤ) (N : ℕ) (m₁ m₂ : ℤ) :
    abjThooftPhase p N (m₁ + m₂) = abjThooftPhase p N m₁ * abjThooftPhase p N m₂ := by
  unfold abjThooftPhase; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem abjThooftPhase_add_angle {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (p₁ p₂ m : ℤ) :
    abjThooftPhase p₁ N₁ m * abjThooftPhase p₂ N₂ m = abjThooftPhase (p₁ * (N₂ : ℤ) + p₂ * (N₁ : ℤ)) (N₁ * N₂) m := by
  unfold abjThooftPhase; rw [← Complex.exp_add]; congr 1; push_cast
  field_simp [Nat.cast_ne_zero.mpr (by omega : N₁ ≠ 0), Nat.cast_ne_zero.mpr (by omega : N₂ ≠ 0)]
theorem abjThooftPhase_eq_tqftBraiding {N : ℕ} (hN : 1 ≤ N) (p m : ℤ) :
    abjThooftPhase p N m = tqftBraiding N p (m : ZMod N) 1 := by
  rw [show (1 : ZMod N) = ((1 : ℤ) : ZMod N) by simp, tqftBraiding_intCast hN]; unfold abjThooftPhase; simp

/-- **'t Hooft Line Invertibility Dichotomy:** For `gcd(|p|, N) = 1` (`N ≥ 1`), `𝒟_{p/N}` acts as
a pure invertible phase on `H_m` (integer Witten electric charge `q_e = p m / N`) iff `(N : ℤ) ∣ m`;
otherwise `(m : ZMod N) ≠ 0` braids nontrivially with `1 ∈ ZMod N` and the condensation projector vanishes. -/
theorem abj_thooft_invertibility_dichotomy {N : ℕ} (hN : 1 ≤ N) {p : ℤ}
    (hcop : Nat.Coprime p.natAbs N) (m : ℤ) :
    ((N : ℤ) ∣ m ↔ (m : ZMod N) = 0) ∧
    ((N : ℤ) ∣ m ↔ abjThooftPhase p N m = 1) ∧
    ((N : ℤ) ∣ m ↔ tqftBraiding N p (m : ZMod N) 1 = 1) ∧
    ((N : ℤ) ∣ m ↔ abjCondensationAction N m = 1) ∧
    ((N : ℤ) ∣ m ↔ ∃ q_e : ℤ, (q_e : ℚ) = (p : ℚ) * (m : ℚ) / (N : ℚ)) ∧
    (¬ ((N : ℤ) ∣ m) →
      (m : ZMod N) ≠ 0 ∧ abjThooftPhase p N m ≠ 1 ∧
      tqftBraiding N p (m : ZMod N) 1 ≠ 1 ∧ abjCondensationAction N m = 0) := by
  have h1 : (N : ℤ) ∣ m ↔ (m : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m N).symm
  have h3 : (N : ℤ) ∣ m ↔ tqftBraiding N p (m : ZMod N) 1 = 1 := by
    rw [h1]; unfold tqftBraiding; rw [mul_one, zmodPhase_eq_one_iff' hN, (intCast_isUnit_of_coprime hcop).mul_right_eq_zero]
  have h2 : (N : ℤ) ∣ m ↔ abjThooftPhase p N m = 1 := by rw [abjThooftPhase_eq_tqftBraiding hN]; exact h3
  have h4 : (N : ℤ) ∣ m ↔ abjCondensationAction N m = 1 := by
    rw [abjCondensationAction_eq_ite hN]; split_ifs with h <;> simp [h]
  have h5 : (N : ℤ) ∣ m ↔ ∃ q_e : ℤ, (q_e : ℚ) = (p : ℚ) * (m : ℚ) / (N : ℚ) := by
    have hNQ : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨fun ⟨k, hk⟩ => ⟨p * k, by rw [hk]; push_cast; field_simp [hNQ]⟩, fun ⟨q_e, hq⟩ => ?_⟩
    have hZ : q_e * (N : ℤ) = p * m := by
      exact_mod_cast (by have := congrArg (· * (N : ℚ)) hq; field_simp [hNQ] at this; exact this :
        (q_e : ℚ) * (N : ℚ) = (p : ℚ) * (m : ℚ))
    have hdvd_Z : (N : ℤ) ∣ p * m := ⟨q_e, by linarith⟩
    have hdvd_pm : N ∣ p.natAbs * m.natAbs := by simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp hdvd_Z
    exact Int.ofNat_dvd_left.mpr (hcop.symm.dvd_of_dvd_mul_left hdvd_pm)
  refine ⟨h1, h2, h3, h4, h5, fun hnd => ⟨mt h1.mpr hnd, mt h2.mpr hnd, mt h3.mpr hnd, ?_⟩⟩
  rw [abjCondensationAction_eq_ite hN, if_neg hnd]

/-! ### 5. Concrete Benchmarks & Master Theorem -/

/-- **Concrete Benchmarks (Part 1):** `α = 1/2` (Semion `𝒜^{2,1}`), `α = 1/3` (`𝒜^{3,1}`),
`1/2 + 1/3 = 5/6` (CRT braided equivalence `𝒜^{2,1} ⊠ 𝒜^{3,1} ≃ 𝒜^{6,5}` & bosonic spin lift
`crtBosonicLevel 2 1 3 1 = 11`), and `1/3 + 1/5 = 8/15` (odd-odd direct CRT Gauss sum). -/
theorem abj_benchmarks_half_third_crt :
    (unifiedTheta 2 1 1 = Complex.I ∧ unifiedGaussSum 2 1 = 1 + Complex.I ∧
      tqftBraiding 2 1 1 1 = -1 ∧ abjThooftPhase 1 2 1 = -1 ∧ abjThooftPhase 1 2 2 = 1) ∧
    ((sMatrix 3 1)ᴴ * sMatrix 3 1 = 1 ∧ ‖unifiedGaussSum 3 1‖ = Real.sqrt 3 ∧
      abjThooftPhase 1 3 1 ≠ 1 ∧ abjThooftPhase 1 3 3 = 1) ∧
    (abjCRTEquiv (N₁ := 2) (N₂ := 3) (by decide) (1, 1) = 1 ∧
      (∀ a₁ b₁ a₂ b₂, tqftBraiding 2 1 a₁ b₁ * tqftBraiding 3 1 a₂ b₂ =
        tqftBraiding 6 5 (abjCRTEquiv (by decide) (a₁, a₂)) (abjCRTEquiv (by decide) (b₁, b₂))) ∧
      crtBosonicLevel 2 1 3 1 = 11 ∧
      unifiedGaussSum 6 11 = unifiedGaussSum 2 1 * unifiedGaussSum 3 1 ∧
      unifiedTheta 6 5 1 = -(unifiedTheta 2 1 1 * unifiedTheta 3 1 1)) ∧
    (unifiedGaussSum 15 8 = unifiedGaussSum 3 1 * unifiedGaussSum 5 1) := by
  have h12 : abjThooftPhase 1 2 1 = -1 := by
    unfold abjThooftPhase; push_cast
    rw [show 2 * Real.pi * Complex.I * (1 * 1 / 2) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
  have h22 : abjThooftPhase 1 2 2 = 1 := ((abj_thooft_invertibility_dichotomy (N := 2) (by omega) (p := 1) (by decide) 2).2.1).mp (by decide)
  have hth21 : unifiedTheta 2 1 1 = Complex.I := by
    simpa [unifiedTheta, evenStackedSpin, evenTheta_zero] using doubleSemion_vs_toricCode.2.1
  have hG21 : unifiedGaussSum 2 1 = 1 + Complex.I := by
    simpa [unifiedGaussSum, evenGaussSum, unifiedTheta, show Even (2 : ℕ) from ⟨1, rfl⟩] using semion_and_u1_4_gaussSum_witnesses.1
  have hB21 : tqftBraiding 2 1 1 1 = -1 := by
    have h := abjThooftPhase_eq_tqftBraiding (N := 2) (by omega) 1 1; simpa [h12] using h.symm
  have hsign6 : unifiedTheta 6 5 1 = -(unifiedTheta 2 1 1 * unifiedTheta 3 1 1) := by
    rw [abjCRTEquiv_preserves_unifiedTheta (N₁ := 2) (N₂ := 3) (by omega) (by omega) (by decide) 1 1 1 1,
      abjCRTEquiv_one_one, show crtBosonicLevel 2 1 3 1 = 11 by decide,
      show (1 : ZMod 6) = ((1 : ℤ) : ZMod 6) by rfl,
      unifiedTheta_intCast_eq_exp (M := 6) (by omega), unifiedTheta_intCast_eq_exp (M := 6) (by omega),
      show bosonicLevel 6 5 = 5 by decide, show bosonicLevel 6 11 = 11 by decide]
    push_cast
    rw [show Real.pi * Complex.I * 11 * 1 ^ 2 / 6 = Real.pi * Complex.I * 5 * 1 ^ 2 / 6 + Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  exact ⟨⟨hth21, hG21, hB21, h12, h22⟩,
    ⟨(sMatrix_unitary (M := 3) (p := 1) (by decide)).1, unifiedGaussSum_norm (M := 3) (p := 1) (by decide),
      ((abj_thooft_invertibility_dichotomy (N := 3) (by omega) (p := 1) (by decide) 1).2.2.2.2.2 (by decide)).2.1,
      ((abj_thooft_invertibility_dichotomy (N := 3) (by omega) (p := 1) (by decide) 3).2.1).mp (by decide)⟩,
    ⟨abjCRTEquiv_one_one (by decide),
      fun a₁ b₁ a₂ b₂ => abjCRTEquiv_preserves_braiding (by omega) (by omega) (by decide) 1 1 a₁ b₁ a₂ b₂,
      by decide, by simpa [show crtBosonicLevel 2 1 3 1 = 11 by decide] using unifiedGaussSum_crt_mul (N₁ := 2) (N₂ := 3) (by decide) 1 1,
      hsign6⟩,
    (unifiedGaussSum_crt_mul_direct (N₁ := 3) (N₂ := 5) (by decide) 1 1 (Or.inr ⟨⟨1, rfl⟩, ⟨2, rfl⟩⟩)).2⟩

/-- **Concrete Benchmarks (Part 2):** `1/4 + 1/4 = 1/2` (bosonic `𝒞₂` decoupling leaving `𝒟_{1/2}`),
`1/6 + 1/6 = 1/3` (braiding `𝒞₂` decoupling leaving `𝒟_{1/3}` + fermionic spin sign `-1`), and
explicit 3D condensation defect fusion evaluations on `S³`, `S¹ × S²`, `L(k; 1)`, `T³`. -/
theorem abj_benchmarks_decoupling_and_condensation :
    (fusionCancel 4 4 1 1 = 2 ∧ fusionOrder 4 4 1 1 = 2 ∧ fusionNum 4 4 1 1 = 1 ∧
      Nat.card (fusionCondSubgroup 4 4 1 1) = 2 ∧
      (∀ y ∈ fusionCondSubgroup 4 4 1 1, stackedTheta2 4 4 1 1 y = 1) ∧
      Nonempty ((ZMod 2 × ZMod 2) ≃+
        (fusionCommutant (N₁ := 4) (N₂ := 4) (by omega) (by omega) 1 1 ⧸ (fusionCondSubgroup 4 4 1 1).addSubgroupOf _))) ∧
    (fusionCancel 6 6 1 1 = 2 ∧ fusionOrder 6 6 1 1 = 3 ∧ fusionNum 6 6 1 1 = 1 ∧
      Nat.card (fusionCondSubgroup 6 6 1 1) = 2 ∧
      stackedTheta2 6 6 1 1 ((3 : ZMod 6), (3 : ZMod 6)) = -1 ∧
      Nonempty ((ZMod 3 × ZMod 3) ≃+
        (fusionCommutant (N₁ := 6) (N₂ := 6) (by omega) (by omega) 1 1 ⧸ (fusionCondSubgroup 6 6 1 1).addSubgroupOf _))) ∧
    (condNorm 2 manifoldS3 = 1 / 2 ∧ condNorm 2 manifoldS1xS2 = 1 ∧
      condNorm 2 (manifoldLens 4 (by omega)) = 1 ∧ condNorm 2 (manifoldLens 3 (by omega)) = 1 / 2 ∧
      condNorm 2 manifoldT3 = 4 ∧
      (∀ Φ, condensationOp 2 manifoldT3 Φ * condensationOp 3 manifoldT3 Φ = condensationOp 6 manifoldT3 Φ) ∧
      (∀ Φ, condensationOp 4 manifoldT3 Φ * condensationOp 6 manifoldT3 Φ = 4 * condensationOp 12 manifoldT3 Φ)) := by
  have h4 := same_denom_abj_fusion_reduction (N := 4) (by omega) (p₁ := 1) (p₂ := 1) (by decide) (by decide)
  have h6 := same_denom_abj_fusion_reduction (N := 6) (by omega) (p₁ := 1) (p₂ := 1) (by decide) (by decide)
  have h6spin : stackedTheta2 6 6 1 1 ((3 : ZMod 6), (3 : ZMod 6)) = -1 := by
    unfold stackedTheta2
    rw [show (3 : ZMod 6) = ((3 : ℤ) : ZMod 6) by rfl, unifiedTheta_intCast_eq_exp (M := 6) (by omega),
      show bosonicLevel 6 1 = 1 by decide, ← Complex.exp_add]; push_cast
    rw [show Real.pi * Complex.I * 1 * 3 ^ 2 / 6 + Real.pi * Complex.I * 1 * 3 ^ 2 / 6 =
        ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
  have hZ2T3 : condNorm 2 manifoldT3 = 4 := by
    have := (condensation_manifold_values (N := 2) 1 (by omega) 0).2.2.2.1; norm_num at this; exact this
  refine ⟨⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.mpr (Or.inr ⟨1, by decide⟩), h4.2.2.2.2.2.2.1⟩,
    ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.2.1, h6spin, h6.2.2.2.2.2.2.1⟩,
    ⟨by simpa using (condensation_manifold_values (N := 2) 1 (by omega) 0).1,
      (condensation_manifold_values (N := 2) 1 (by omega) 0).2.1,
      by have := (condensation_manifold_values (N := 2) 4 (by omega) 0).2.2.1
         rw [show Nat.gcd 4 2 = 2 by decide] at this; norm_num at this; exact this,
      by have := (condensation_manifold_values (N := 2) 3 (by omega) 0).2.2.1
         rw [show Nat.gcd 3 2 = 1 by decide] at this; norm_num at this; exact this,
      hZ2T3,
      fun Φ => condensationOp_mul_coprime (M := 2) (N := 3) (by decide) manifoldT3 Φ,
      fun Φ => by
        have h := condensationOp_mul_general (M := 4) (N := 6) manifoldT3 Φ
        dsimp only at h
        simp only [show Nat.gcd 4 6 = 2 by decide, show Nat.lcm 4 6 = 12 by decide, hZ2T3] at h; exact h⟩⟩

/-- **Master Summary Theorem for General 4D Non-Invertible ABJ Axial Symmetry Defects `𝒟_{p/N}`.** -/
theorem noninvertible_abj_defects_4d_master :
    (∀ {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hcop : Nat.Coprime N₁ N₂) (p₁ p₂ : ℤ),
      have : NeZero (N₁ * N₂) := ⟨mul_ne_zero (NeZero.ne N₁) (NeZero.ne N₂)⟩
      abjCRTEquiv hcop (1, 1) = 1 ∧
      (∀ a₁ b₁ a₂ b₂, tqftBraiding N₁ p₁ a₁ b₁ * tqftBraiding N₂ p₂ a₂ b₂ =
        tqftBraiding (N₁ * N₂) (p₁ * (N₂ : ℤ) + p₂ * (N₁ : ℤ))
          (abjCRTEquiv hcop (a₁, a₂)) (abjCRTEquiv hcop (b₁, b₂))) ∧
      unifiedGaussSum (N₁ * N₂) (crtBosonicLevel N₁ p₁ N₂ p₂) = unifiedGaussSum N₁ p₁ * unifiedGaussSum N₂ p₂) ∧
    (∀ {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) {p₁ p₂ : ℤ},
      Nat.Coprime p₁.natAbs N₁ → Nat.Coprime p₂.natAbs N₂ →
      Nat.card (fusionCondSubgroup N₁ N₂ p₁ p₂) = fusionCancel N₁ N₂ p₁ p₂ ∧
      Nonempty ((ZMod (fusionOrder N₁ N₂ p₁ p₂) × ZMod (fusionDecOrder N₁ N₂ p₁ p₂)) ≃+
        (fusionCommutant hN₁ hN₂ p₁ p₂ ⧸ (fusionCondSubgroup N₁ N₂ p₁ p₂).addSubgroupOf _)) ∧
      ((∀ y ∈ fusionCondSubgroup N₁ N₂ p₁ p₂, stackedTheta2 N₁ N₂ p₁ p₂ y = 1) ↔
        Even (fusionBosonicNum N₁ N₂ p₁ p₂ * (fusionOrder N₁ N₂ p₁ p₂ : ℤ)))) ∧
    (∀ {N : ℕ} [NeZero N] {p : ℤ}, Nat.Coprime p.natAbs N →
      fusionCondSubgroup N N p (-p) = diagonalSubgroup N ∧
      (∀ x ∈ diagonalSubgroup N, unifiedStackedSpin N p x = 1) ∧ Nat.card (diagonalSubgroup N) = N) ∧
    (∀ {M N : ℕ} [NeZero M] [NeZero N] (M3 : Closed3ManifoldHomology) (Φ : (Fin M3.b1 → ℤ) × ℤ),
      have : NeZero (Nat.lcm M N) := ⟨Nat.lcm_ne_zero (NeZero.ne M) (NeZero.ne N)⟩
      condensationOp 1 M3 Φ = 1 ∧
      condensationOp M M3 Φ * condensationOp N M3 Φ =
        condNorm (Nat.gcd M N) M3 * condensationOp (Nat.lcm M N) M3 Φ) ∧
    (∀ {N : ℕ}, 1 ≤ N → ∀ {p : ℤ}, Nat.Coprime p.natAbs N → ∀ m : ℤ,
      ((N : ℤ) ∣ m ↔ abjThooftPhase p N m = 1) ∧
      ((N : ℤ) ∣ m ↔ tqftBraiding N p (m : ZMod N) 1 = 1) ∧
      ((N : ℤ) ∣ m ↔ ∃ q_e : ℤ, (q_e : ℚ) = (p : ℚ) * (m : ℚ) / (N : ℚ))) := by
  refine ⟨fun {N₁ N₂} _ _ hcop p₁ p₂ =>
      ⟨abjCRTEquiv_one_one hcop,
        fun a₁ b₁ a₂ b₂ => abjCRTEquiv_preserves_braiding (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁))
          (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₂)) hcop p₁ p₂ a₁ b₁ a₂ b₂,
        unifiedGaussSum_crt_mul hcop p₁ p₂⟩,
    fun {N₁ N₂} hN₁ hN₂ {p₁ p₂} hcop₁ hcop₂ => ?_,
    fun {N} _ {p} hcop => ?_,
    fun {M N} _ _ M3 Φ => ⟨condensationOp_one M3 Φ, condensationOp_mul_general M3 Φ⟩,
    fun {N} hN {p} hcop m => ?_⟩
  · have hb := general_abj_fusion_braiding_reduction hN₁ hN₂ hcop₁ hcop₂
    have hs := general_abj_fusion_spin_reduction hN₁ hN₂ hcop₁ hcop₂
    rcases hb.2.2.2.2.2 with ⟨e, _, _⟩; exact ⟨hb.1, ⟨e⟩, hs.1⟩
  · have hc := conjugate_abj_fusion_pure_condensation hcop
    exact ⟨hc.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2⟩
  · have ht := abj_thooft_invertibility_dichotomy hN hcop m
    exact ⟨ht.2.1, ht.2.2.1, ht.2.2.2.2.1⟩

end EverythingIsALie.GeneralizedSymmetries.ABJDefects4D
