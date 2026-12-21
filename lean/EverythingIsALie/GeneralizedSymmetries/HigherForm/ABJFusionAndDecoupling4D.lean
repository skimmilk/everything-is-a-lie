/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.TQFT.MTC.EvenOrderAbelianTQFT

/-!
# General 4D ABJ Rational-Angle Fusion & Orthogonal Witt/Gauging Reduction

Provides the algebraic and braided-TQFT fusion machinery for general 4D non-invertible ABJ axial
defects `𝒟_{p/N}` (`gcd(|p|, N) = 1`, `N ≥ 1`), building on `AbelianTQFTCondensation.lean` and
`EvenOrderAbelianTQFT.lean`:

1. **Universal Bosonic Spin Lift (`bosonicLevel`):** Proves `unifiedTheta M p (z : ZMod M) =
   exp(π i · bosonicLevel M p · z² / M)` for all `M ≥ 1` and `p, z : ℤ`.
2. **General Rational-Angle Fusion & Orthogonal Witt/Gauging Reduction (`𝒟_{p₁/N₁} × 𝒟_{p₂/N₂}`):**
   For arbitrary reduced fractions `p₁ / N₁` and `p₂ / N₂` (`g₀ = gcd(N₁, N₂)`, `L = lcm(N₁, N₂)`,
   `c = gcd(|p₁ (N₂/g₀) + p₂ (N₁/g₀)|, L)`, `M = L / c`, `d₀ = g₀ / c`, `q = (p₁ n₂ + p₂ n₁) / c`),
   constructs the isotropic condensation subgroup `K = ⟨(M, M)⟩` of order `c`, its commutant `K⊥`
   of order `N₁ N₂ / c` containing `(1, 1)` and `v⊥ = (p₂ n₁, -p₁ n₂)`, and the explicit braided
   isomorphism `ZMod M × ZMod d₀ ≃+ K⊥ / K` factoring `B_stack` into `𝒜^{M, q} ⊠ 𝒜^{d₀, p₁ p₂ q}`.
3. **Exact Bosonic Spin Criterion & Spin Reduction:** Proves `(∀ y ∈ K, θ_stack(y) = 1) ↔
   Even (qB * M)` together with exact `K`-invariance and spin factorization on `K⊥ / K`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.ABJDefects4D

open EverythingIsALie.Gauge EverythingIsALie.TQFT.AbelianTQFT
open EverythingIsALie.TQFT.EvenAbelianTQFT
open scoped Matrix

/-! ### 1. Shared Phase Helpers & Universal Bosonic Spin Lift -/

lemma int_even_natCast_iff {n : ℕ} : Even (n : ℤ) ↔ Even n :=
  ⟨fun ⟨k, hk⟩ => ⟨k.natAbs, by omega⟩, fun ⟨k, hk⟩ => ⟨k, by omega⟩⟩
lemma int_odd_natCast_iff {n : ℕ} : Odd (n : ℤ) ↔ Odd n := by
  rw [← Int.not_even_iff_odd, ← Nat.not_even_iff_odd, int_even_natCast_iff]
lemma zmodPhase_intCast {M : ℕ} (hM : 1 ≤ M) (z : ℤ) :
    zmodPhase M (z : ZMod M) = Complex.exp (2 * Real.pi * Complex.I * ((z : ℂ) / (M : ℂ))) := by
  have : NeZero M := ⟨by omega⟩; have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases (by rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp : (M : ℤ) ∣ (z - (((z : ZMod M).val : ℕ) : ℤ))) with ⟨q, hq⟩
  have hqC : (z : ℂ) = (((z : ZMod M).val : ℕ) : ℂ) + (M : ℂ) * (q : ℂ) := by exact_mod_cast (by linarith : z = (((z : ZMod M).val : ℕ) : ℤ) + (M : ℤ) * q)
  unfold zmodPhase; rw [show 2 * Real.pi * Complex.I * ((z : ℂ) / (M : ℂ)) =
      2 * Real.pi * Complex.I * ((((z : ZMod M).val : ℕ) : ℂ) / (M : ℂ)) + (q : ℂ) * (2 * Real.pi * Complex.I) by rw [hqC]; field_simp [hM0],
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
theorem tqftBraiding_intCast {M : ℕ} (hM : 1 ≤ M) (p a b : ℤ) :
    tqftBraiding M p (a : ZMod M) (b : ZMod M) = Complex.exp (2 * Real.pi * Complex.I * ((p : ℂ) * (a : ℂ) * (b : ℂ) / (M : ℂ))) := by
  unfold tqftBraiding; rw [show (p : ZMod M) * (a : ZMod M) * (b : ZMod M) = ((p * a * b : ℤ) : ZMod M) by push_cast; rfl, zmodPhase_intCast hM]; push_cast; rfl
lemma zmodPhase_eq_one_iff' {M : ℕ} (hM : 1 ≤ M) (a : ZMod M) : zmodPhase M a = 1 ↔ a = 0 := by
  have : NeZero M := ⟨by omega⟩
  refine ⟨fun ha => (zmodBicharacter_spec hM).nondegen a (fun b => ?_), by rintro rfl; simp [zmodPhase]⟩
  have hpow : ∀ n : ℕ, zmodPhase M ((n : ZMod M) * a) = (zmodPhase M a) ^ n := fun n => by
    induction n with
    | zero => simp [zmodPhase]
    | succ k ih => have hadd := (zmodBicharacter_spec hM).add_left ((k : ZMod M) * a) a 1; simp only [zmodBicharacter, mul_one] at hadd; rw [Nat.cast_succ, add_mul, one_mul, hadd, ih, pow_succ]
  unfold zmodBicharacter; rw [mul_comm, ← ZMod.natCast_zmod_val b, hpow, ha, one_pow]
/-- Canonical bosonic lift of level `p` for `𝒜^{M, p}`: `p` when `M * p` is even, else `p + M`. -/
def bosonicLevel (M : ℕ) (p : ℤ) : ℤ := if Even M ∨ Even p then p else p + (M : ℤ)
theorem bosonicLevel_even_prod (M : ℕ) (p : ℤ) : Even ((M : ℤ) * bosonicLevel M p) := by
  unfold bosonicLevel; split_ifs with h
  · rcases h with ⟨k, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨(k : ℤ) * p, by push_cast; ring⟩
    · exact ⟨(M : ℤ) * r, by ring⟩
  · push Not at h; rcases Nat.not_even_iff_odd.mp h.1 with ⟨k, rfl⟩; rcases Int.not_even_iff_odd.mp h.2 with ⟨r, rfl⟩
    exact ⟨((2 * k + 1 : ℕ) : ℤ) * (r + (k : ℤ) + 1), by push_cast; ring⟩
theorem bosonicLevel_mod_eq (M : ℕ) (p : ℤ) : (bosonicLevel M p : ZMod M) = (p : ZMod M) := by unfold bosonicLevel; split_ifs <;> simp
theorem bosonicLevel_eq_self_of_even_prod {M : ℕ} {p : ℤ} (heven : Even ((M : ℤ) * p)) : bosonicLevel M p = p := by
  unfold bosonicLevel; rw [if_pos]; rcases Int.even_mul.mp heven with hM | hp
  · exact Or.inl (int_even_natCast_iff.mp hM)
  · exact Or.inr hp

/-- **Universal Bosonic Spin Formula:** For ALL `M ≥ 1`, `p : ℤ`, and `z : ℤ`,
`unifiedTheta M p (z : ZMod M) = exp(π i · bosonicLevel M p · z² / M)`. -/
theorem unifiedTheta_intCast_eq_exp {M : ℕ} (hM : 1 ≤ M) (p z : ℤ) :
    unifiedTheta M p (z : ZMod M) =
      Complex.exp (Real.pi * Complex.I * (bosonicLevel M p : ℂ) * ((z : ℂ) ^ 2) / (M : ℂ)) := by
  have : NeZero M := ⟨by omega⟩; unfold unifiedTheta; split_ifs with heven
  · rw [evenTheta_intCast hM heven]; simp [bosonicLevel, heven]
  · rcases Nat.not_even_iff_odd.mp heven with ⟨k, rfl⟩
    have h2k1 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
    have hinv : invTwo (2 * k + 1) = (((k + 1 : ℕ) : ℤ) : ZMod (2 * k + 1)) := by
      unfold invTwo; rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]; simp
    unfold tqftHalfSpin
    rw [hinv, show (p : ZMod (2 * k + 1)) * (((k + 1 : ℕ) : ℤ) : ZMod (2 * k + 1)) *
        (z : ZMod (2 * k + 1)) * (z : ZMod (2 * k + 1)) =
        ((p * ((k + 1 : ℕ) : ℤ) * z * z : ℤ) : ZMod (2 * k + 1)) by push_cast; rfl,
      zmodPhase_intCast hM]; unfold bosonicLevel
    by_cases hp : Even p
    · rw [if_pos (Or.inr hp)]; rcases hp with ⟨r, rfl⟩
      rw [show 2 * Real.pi * Complex.I * ((((r + r) * ((k + 1 : ℕ) : ℤ) * z * z : ℤ) : ℂ) / ((2 * k + 1 : ℕ) : ℂ)) =
          Real.pi * Complex.I * (((r + r : ℤ) : ℂ)) * ((z : ℂ) ^ 2) / ((2 * k + 1 : ℕ) : ℂ) +
          ((r * z ^ 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [h2k1]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · rw [if_neg (by rintro (h | h); exact heven h; exact hp h)]; rcases Int.not_even_iff_odd.mp hp with ⟨r, rfl⟩
      rw [show 2 * Real.pi * Complex.I * ((((2 * r + 1) * ((k + 1 : ℕ) : ℤ) * z * z : ℤ) : ℂ) / ((2 * k + 1 : ℕ) : ℂ)) =
          Real.pi * Complex.I * (((2 * r + 1 + ((2 * k + 1 : ℕ) : ℤ) : ℤ) : ℂ)) * ((z : ℂ) ^ 2) / ((2 * k + 1 : ℕ) : ℂ) +
          ((r * z ^ 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [h2k1]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### 2. General Rational-Angle Fusion & Orthogonal Witt / Gauging Reduction -/

/-- Stacked mutual braiding and bosonic topological spin on `𝒜^{N₁, p₁} ⊠ 𝒜^{N₂, p₂}`. -/
noncomputable def stackedBraiding2 (N₁ N₂ : ℕ) (p₁ p₂ : ℤ) (x y : ZMod N₁ × ZMod N₂) : ℂ :=
  tqftBraiding N₁ p₁ x.1 y.1 * tqftBraiding N₂ p₂ x.2 y.2
noncomputable def stackedTheta2 (N₁ N₂ : ℕ) (p₁ p₂ : ℤ) (x : ZMod N₁ × ZMod N₂) : ℂ :=
  unifiedTheta N₁ p₁ x.1 * unifiedTheta N₂ p₂ x.2

theorem stackedTheta2_add {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (p₁ p₂ : ℤ) (x y : ZMod N₁ × ZMod N₂) :
    stackedTheta2 N₁ N₂ p₁ p₂ (x + y) = stackedTheta2 N₁ N₂ p₁ p₂ x * stackedTheta2 N₁ N₂ p₁ p₂ y * stackedBraiding2 N₁ N₂ p₁ p₂ x y := by
  unfold stackedTheta2 stackedBraiding2; rw [Prod.fst_add, Prod.snd_add, unifiedTheta_add hN₁, unifiedTheta_add hN₂]; ring
private lemma stackedBraiding2_add_left {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (p₁ p₂ : ℤ) (a b y : ZMod N₁ × ZMod N₂) :
    stackedBraiding2 N₁ N₂ p₁ p₂ (a + b) y = stackedBraiding2 N₁ N₂ p₁ p₂ a y * stackedBraiding2 N₁ N₂ p₁ p₂ b y := by
  unfold stackedBraiding2 tqftBraiding; simp only [Prod.fst_add, Prod.snd_add]
  have h1 := (zmodBicharacter_spec hN₁).add_left ((p₁ : ZMod N₁) * a.1 * y.1) ((p₁ : ZMod N₁) * b.1 * y.1) 1
  have h2 := (zmodBicharacter_spec hN₂).add_left ((p₂ : ZMod N₂) * a.2 * y.2) ((p₂ : ZMod N₂) * b.2 * y.2) 1
  simp only [zmodBicharacter, mul_one] at h1 h2
  rw [show (p₁ : ZMod N₁) * (a.1 + b.1) * y.1 = (p₁ : ZMod N₁) * a.1 * y.1 + (p₁ : ZMod N₁) * b.1 * y.1 by ring,
    show (p₂ : ZMod N₂) * (a.2 + b.2) * y.2 = (p₂ : ZMod N₂) * a.2 * y.2 + (p₂ : ZMod N₂) * b.2 * y.2 by ring, h1, h2]; ring
private lemma stackedBraiding2_symm (N₁ N₂ : ℕ) (p₁ p₂ : ℤ) (x y : ZMod N₁ × ZMod N₂) :
    stackedBraiding2 N₁ N₂ p₁ p₂ x y = stackedBraiding2 N₁ N₂ p₁ p₂ y x := by unfold stackedBraiding2 tqftBraiding; congr 2 <;> ring
private lemma stackedBraiding2_neg_left {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (p₁ p₂ : ℤ) (a y : ZMod N₁ × ZMod N₂) :
    stackedBraiding2 N₁ N₂ p₁ p₂ (-a) y = star (stackedBraiding2 N₁ N₂ p₁ p₂ a y) := by
  unfold stackedBraiding2 tqftBraiding
  have h1 := (zmodBicharacter_spec hN₁).star_eq ((p₁ : ZMod N₁) * a.1 * y.1) 1
  have h2 := (zmodBicharacter_spec hN₂).star_eq ((p₂ : ZMod N₂) * a.2 * y.2) 1
  simp only [zmodBicharacter, mul_one] at h1 h2; rw [star_mul', h1, h2, Prod.fst_neg, Prod.snd_neg]; congr 2 <;> ring

/-- Arithmetic parameters of `𝒟_{p₁/N₁} × 𝒟_{p₂/N₂}`: condensation order `c`, reduced order `M`,
reduced numerator `q`, decoupled neutral sector order `d₀`, and bosonic lifted numerator `qB`. -/
def fusionCancel (N₁ N₂ : ℕ) (p₁ p₂ : ℤ) : ℕ :=
  Nat.gcd (p₁ * ((N₂ / Nat.gcd N₁ N₂ : ℕ) : ℤ) + p₂ * ((N₁ / Nat.gcd N₁ N₂ : ℕ) : ℤ)).natAbs (Nat.lcm N₁ N₂)
def fusionOrder (N₁ N₂ : ℕ) (p₁ p₂ : ℤ) : ℕ := Nat.lcm N₁ N₂ / fusionCancel N₁ N₂ p₁ p₂
def fusionNum (N₁ N₂ : ℕ) (p₁ p₂ : ℤ) : ℤ :=
  (p₁ * ((N₂ / Nat.gcd N₁ N₂ : ℕ) : ℤ) + p₂ * ((N₁ / Nat.gcd N₁ N₂ : ℕ) : ℤ)) / (fusionCancel N₁ N₂ p₁ p₂ : ℤ)
def fusionDecOrder (N₁ N₂ : ℕ) (p₁ p₂ : ℤ) : ℕ := Nat.gcd N₁ N₂ / fusionCancel N₁ N₂ p₁ p₂
def fusionBosonicNum (N₁ N₂ : ℕ) (p₁ p₂ : ℤ) : ℤ :=
  (bosonicLevel N₁ p₁ * ((N₂ / Nat.gcd N₁ N₂ : ℕ) : ℤ) +
   bosonicLevel N₂ p₂ * ((N₁ / Nat.gcd N₁ N₂ : ℕ) : ℤ)) / (fusionCancel N₁ N₂ p₁ p₂ : ℤ)

private lemma coprime_cancel_side {A B c g : ℕ} {r s : ℤ} (hcop : Nat.Coprime A B)
    (hr : Nat.Coprime r.natAbs (g * A)) (hdvd : (c : ℤ) ∣ (r * (B : ℤ) + s * (A : ℤ))) : Nat.Coprime c A := by
  rw [Nat.coprime_iff_gcd_eq_one]; set d := Nat.gcd c A; have hdA : d ∣ A := Nat.gcd_dvd_right c A
  have hdrB : d ∣ r.natAbs * B := by
    have : (d : ℤ) ∣ r * (B : ℤ) := by
      simpa using dvd_sub (dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left c A)) hdvd)
        (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hdA) s)
    simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp this
  exact Nat.dvd_one.mp (hr.gcd_eq_one ▸ Nat.dvd_gcd
    ((hcop.coprime_dvd_left hdA).dvd_of_dvd_mul_right hdrB) (dvd_trans hdA (dvd_mul_left A g)))

/-- Core arithmetic specification for `fusionCancel`, `fusionOrder`, `fusionNum`, `fusionDecOrder`. -/
theorem fusion_arith_spec {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) {p₁ p₂ : ℤ}
    (hcop₁ : Nat.Coprime p₁.natAbs N₁) (hcop₂ : Nat.Coprime p₂.natAbs N₂) :
    let g₀ := Nat.gcd N₁ N₂; let L := Nat.lcm N₁ N₂; let n₁ := N₁ / g₀; let n₂ := N₂ / g₀
    let c := fusionCancel N₁ N₂ p₁ p₂; let M := fusionOrder N₁ N₂ p₁ p₂
    let q := fusionNum N₁ N₂ p₁ p₂; let d₀ := fusionDecOrder N₁ N₂ p₁ p₂
    1 ≤ c ∧ c ∣ g₀ ∧ c ∣ L ∧ 1 ≤ M ∧ 1 ≤ d₀ ∧ c * M = L ∧ c * d₀ = g₀ ∧ M = d₀ * n₁ * n₂ ∧
    (c : ℤ) * q = p₁ * (n₂ : ℤ) + p₂ * (n₁ : ℤ) ∧ Nat.Coprime q.natAbs M ∧
    Nat.Coprime (p₁ * p₂ * q).natAbs d₀ ∧ Nat.Coprime c n₁ ∧ Nat.Coprime c n₂ ∧
    ((p₁ : ℚ) / (N₁ : ℚ) + (p₂ : ℚ) / (N₂ : ℚ) = (q : ℚ) / (M : ℚ)) := by
  intro g₀ L n₁ n₂ c M q d₀
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left N₂ (by omega)
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hc_pos : 0 < c := Nat.gcd_pos_of_pos_right _ hL_pos; have hc_dvd_L : c ∣ L := Nat.gcd_dvd_right _ L
  have hgn1 : g₀ * n₁ = N₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left N₁ N₂)
  have hgn2 : g₀ * n₂ = N₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right N₁ N₂)
  have hcop_n : Nat.Coprime n₁ n₂ := Nat.coprime_div_gcd_div_gcd hg₀_pos
  have hL_eq : L = g₀ * (n₁ * n₂) := Nat.eq_of_mul_eq_mul_left hg₀_pos (by
    calc g₀ * L = N₁ * N₂ := Nat.gcd_mul_lcm N₁ N₂
      _ = (g₀ * n₁) * (g₀ * n₂) := by rw [hgn1, hgn2]
      _ = g₀ * (g₀ * (n₁ * n₂)) := by ring)
  have hnum_dvd : (c : ℤ) ∣ (p₁ * (n₂ : ℤ) + p₂ * (n₁ : ℤ)) := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ L)
  have hcop_cn1 : Nat.Coprime c n₁ := coprime_cancel_side hcop_n (hgn1.symm ▸ hcop₁) hnum_dvd
  have hcop_cn2 : Nat.Coprime c n₂ := coprime_cancel_side hcop_n.symm (hgn2.symm ▸ hcop₂) (by simpa [add_comm] using hnum_dvd)
  have hc_dvd_g₀ : c ∣ g₀ := (hcop_cn1.mul_right hcop_cn2).dvd_of_dvd_mul_right (hL_eq ▸ hc_dvd_L)
  have hcM : c * M = L := Nat.mul_div_cancel' hc_dvd_L; have hcd₀ : c * d₀ = g₀ := Nat.mul_div_cancel' hc_dvd_g₀
  have hM_pos : 1 ≤ M := Nat.div_pos (Nat.le_of_dvd hL_pos hc_dvd_L) hc_pos
  have hd₀_pos : 1 ≤ d₀ := Nat.div_pos (Nat.le_of_dvd hg₀_pos hc_dvd_g₀) hc_pos
  have hM_eq : M = d₀ * n₁ * n₂ := Nat.eq_of_mul_eq_mul_left hc_pos (by
    calc c * M = L := hcM
      _ = g₀ * (n₁ * n₂) := hL_eq
      _ = (c * d₀) * (n₁ * n₂) := by rw [hcd₀]
      _ = c * (d₀ * n₁ * n₂) := by ring)
  have hcq : (c : ℤ) * q = p₁ * (n₂ : ℤ) + p₂ * (n₁ : ℤ) := Int.mul_ediv_cancel' hnum_dvd
  have hcop_qM : Nat.Coprime q.natAbs M := by
    have habs : c * q.natAbs = (p₁ * (n₂ : ℤ) + p₂ * (n₁ : ℤ)).natAbs := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hcq
    rw [show q.natAbs = (p₁ * (n₂ : ℤ) + p₂ * (n₁ : ℤ)).natAbs / c by rw [← habs, Nat.mul_div_cancel_left _ hc_pos]]
    exact Nat.coprime_div_gcd_div_gcd hc_pos
  have hd₀_dvd_g₀ : d₀ ∣ g₀ := ⟨c, by rw [mul_comm, hcd₀]⟩
  have hcop_dec : Nat.Coprime (p₁ * p₂ * q).natAbs d₀ := by
    rw [Int.natAbs_mul, Int.natAbs_mul]
    exact ((hcop₁.coprime_dvd_right (dvd_trans hd₀_dvd_g₀ (Nat.gcd_dvd_left N₁ N₂))).mul_left
      (hcop₂.coprime_dvd_right (dvd_trans hd₀_dvd_g₀ (Nat.gcd_dvd_right N₁ N₂)))).mul_left
      (hcop_qM.coprime_dvd_right ⟨n₁ * n₂, by rw [hM_eq]; ring⟩)
  have hfrac : (p₁ : ℚ) / (N₁ : ℚ) + (p₂ : ℚ) / (N₂ : ℚ) = (q : ℚ) / (M : ℚ) := by
    have hN1Q : (c : ℚ) * (d₀ : ℚ) * (n₁ : ℚ) = (N₁ : ℚ) := by exact_mod_cast (by rw [hcd₀, hgn1] : c * d₀ * n₁ = N₁)
    have hN2Q : (c : ℚ) * (d₀ : ℚ) * (n₂ : ℚ) = (N₂ : ℚ) := by exact_mod_cast (by rw [hcd₀, hgn2] : c * d₀ * n₂ = N₂)
    have hMeqQ : (M : ℚ) = (d₀ : ℚ) * (n₁ : ℚ) * (n₂ : ℚ) := by exact_mod_cast hM_eq
    have hcqQ : (c : ℚ) * (q : ℚ) = (p₁ : ℚ) * (n₂ : ℚ) + (p₂ : ℚ) * (n₁ : ℚ) := by exact_mod_cast hcq
    have hn10 : (n₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by intro h; rw [h, mul_zero] at hgn1; omega)
    have hn20 : (n₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by intro h; rw [h, mul_zero] at hgn2; omega)
    rw [← hN1Q, ← hN2Q, hMeqQ]; field_simp [Nat.cast_ne_zero.mpr (by omega : c ≠ 0),
      Nat.cast_ne_zero.mpr (by omega : d₀ ≠ 0), hn10, hn20]; linear_combination -hcqQ
  exact ⟨hc_pos, hc_dvd_g₀, hc_dvd_L, hM_pos, hd₀_pos, hcM, hcd₀, hM_eq, hcq,
    hcop_qM, hcop_dec, hcop_cn1, hcop_cn2, hfrac⟩

private lemma fusion_bilinear_alg {c d₀ n₁ n₂ N₁ N₂ M p₁ p₂ q a b a' b' : ℂ}
    (hc0 : c ≠ 0) (hd0 : d₀ ≠ 0) (hn10 : n₁ ≠ 0) (hn20 : n₂ ≠ 0)
    (hN1 : c * d₀ * n₁ = N₁) (hN2 : c * d₀ * n₂ = N₂) (hM : d₀ * n₁ * n₂ = M)
    (hcq : c * q = p₁ * n₂ + p₂ * n₁) :
    p₁ * (a + b * (p₂ * n₁)) * (a' + b' * (p₂ * n₁)) / N₁ +
      p₂ * (a - b * (p₁ * n₂)) * (a' - b' * (p₁ * n₂)) / N₂ =
      q * a * a' / M + p₁ * p₂ * q * b * b' / d₀ := by
  rw [← hN1, ← hN2, ← hM]; field_simp [hc0, hd0, hn10, hn20]
  linear_combination -(a * a' + p₁ * p₂ * n₁ * n₂ * b * b') * hcq

/-- Isotropic condensation subgroup `K = ⟨(M, M)⟩`, braiding commutant `K⊥`, and neutral generator
`v⊥ = (p₂ n₁, -p₁ n₂)` inside `ZMod N₁ × ZMod N₂`. -/
def fusionCondSubgroup (N₁ N₂ : ℕ) (p₁ p₂ : ℤ) : AddSubgroup (ZMod N₁ × ZMod N₂) :=
  AddSubgroup.zmultiples (((fusionOrder N₁ N₂ p₁ p₂ : ℕ) : ZMod N₁), ((fusionOrder N₁ N₂ p₁ p₂ : ℕ) : ZMod N₂))

def fusionCommutant {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (p₁ p₂ : ℤ) :
    AddSubgroup (ZMod N₁ × ZMod N₂) where
  carrier := { x | ∀ y ∈ fusionCondSubgroup N₁ N₂ p₁ p₂, stackedBraiding2 N₁ N₂ p₁ p₂ x y = 1 }
  zero_mem' := fun _ _ => by unfold stackedBraiding2 tqftBraiding; simp [zmodPhase]
  add_mem' := fun ha hb y hy => by rw [stackedBraiding2_add_left hN₁ hN₂, ha y hy, hb y hy, mul_one]
  neg_mem' := fun ha y hy => by rw [stackedBraiding2_neg_left hN₁ hN₂, ha y hy, star_one]

def fusionDecGen (N₁ N₂ : ℕ) (p₁ p₂ : ℤ) : ZMod N₁ × ZMod N₂ :=
  let g₀ := Nat.gcd N₁ N₂
  (((p₂ * ((N₁ / g₀ : ℕ) : ℤ) : ℤ) : ZMod N₁), ((-(p₁ * ((N₂ / g₀ : ℕ) : ℤ)) : ℤ) : ZMod N₂))

private lemma fusion_complex_scales {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) {p₁ p₂ : ℤ}
    (hcop₁ : Nat.Coprime p₁.natAbs N₁) (hcop₂ : Nat.Coprime p₂.natAbs N₂) :
    let g₀ := Nat.gcd N₁ N₂; let n₁ := N₁ / g₀; let n₂ := N₂ / g₀
    let c := fusionCancel N₁ N₂ p₁ p₂; let M := fusionOrder N₁ N₂ p₁ p₂; let d₀ := fusionDecOrder N₁ N₂ p₁ p₂
    (c : ℂ) ≠ 0 ∧ (d₀ : ℂ) ≠ 0 ∧ (n₁ : ℂ) ≠ 0 ∧ (n₂ : ℂ) ≠ 0 ∧
    (c : ℂ) * (d₀ : ℂ) * (n₁ : ℂ) = (N₁ : ℂ) ∧ (c : ℂ) * (d₀ : ℂ) * (n₂ : ℂ) = (N₂ : ℂ) ∧
    (d₀ : ℂ) * (n₁ : ℂ) * (n₂ : ℂ) = (M : ℂ) := by
  intro g₀ n₁ n₂ c M d₀
  rcases fusion_arith_spec hN₁ hN₂ hcop₁ hcop₂ with ⟨hc_pos, _, _, _, hd₀_pos, _, hcd₀, hM_eq, _, _, _, _, _, _⟩
  have hgn1 : g₀ * n₁ = N₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left N₁ N₂)
  have hgn2 : g₀ * n₂ = N₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right N₁ N₂)
  exact ⟨Nat.cast_ne_zero.mpr (by omega : c ≠ 0), Nat.cast_ne_zero.mpr (by omega : d₀ ≠ 0),
    Nat.cast_ne_zero.mpr (by intro h; rw [h, mul_zero] at hgn1; omega),
    Nat.cast_ne_zero.mpr (by intro h; rw [h, mul_zero] at hgn2; omega),
    by exact_mod_cast (by rw [hcd₀, hgn1] : c * d₀ * n₁ = N₁),
    by exact_mod_cast (by rw [hcd₀, hgn2] : c * d₀ * n₂ = N₂), by exact_mod_cast hM_eq.symm⟩

/-- Explicit orthogonal braiding formula for linear combinations of `(1, 1)` and `v⊥`. -/
theorem stackedBraiding2_basis {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) {p₁ p₂ : ℤ}
    (hcop₁ : Nat.Coprime p₁.natAbs N₁) (hcop₂ : Nat.Coprime p₂.natAbs N₂) (a b a' b' : ℤ) :
    let M := fusionOrder N₁ N₂ p₁ p₂; let q := fusionNum N₁ N₂ p₁ p₂
    let d₀ := fusionDecOrder N₁ N₂ p₁ p₂; let v := fusionDecGen N₁ N₂ p₁ p₂
    stackedBraiding2 N₁ N₂ p₁ p₂
      (a • ((1 : ZMod N₁), (1 : ZMod N₂)) + b • v) (a' • ((1 : ZMod N₁), (1 : ZMod N₂)) + b' • v) =
      tqftBraiding M q (a : ZMod M) (a' : ZMod M) * tqftBraiding d₀ (p₁ * p₂ * q) (b : ZMod d₀) (b' : ZMod d₀) := by
  intro M q d₀ v
  rcases fusion_arith_spec hN₁ hN₂ hcop₁ hcop₂ with ⟨_, _, _, hM_pos, hd₀_pos, _, _, _, hcq, _, _, _, _, _⟩
  rcases fusion_complex_scales hN₁ hN₂ hcop₁ hcop₂ with ⟨hc0, hd0, hn10, hn20, hN1C, hN2C, hMeqC⟩
  set g₀ := Nat.gcd N₁ N₂; set n₁ := N₁ / g₀; set n₂ := N₂ / g₀; unfold stackedBraiding2
  rw [show (a • ((1 : ZMod N₁), (1 : ZMod N₂)) + b • v).1 = ((a + b * (p₂ * (n₁ : ℤ)) : ℤ) : ZMod N₁) by
        simp [v, fusionDecGen, g₀, n₁, zsmul_eq_mul],
    show (a • ((1 : ZMod N₁), (1 : ZMod N₂)) + b • v).2 = ((a - b * (p₁ * (n₂ : ℤ)) : ℤ) : ZMod N₂) by
        simp [v, fusionDecGen, g₀, n₂, zsmul_eq_mul, sub_eq_add_neg],
    show (a' • ((1 : ZMod N₁), (1 : ZMod N₂)) + b' • v).1 = ((a' + b' * (p₂ * (n₁ : ℤ)) : ℤ) : ZMod N₁) by
        simp [v, fusionDecGen, g₀, n₁, zsmul_eq_mul],
    show (a' • ((1 : ZMod N₁), (1 : ZMod N₂)) + b' • v).2 = ((a' - b' * (p₁ * (n₂ : ℤ)) : ℤ) : ZMod N₂) by
        simp [v, fusionDecGen, g₀, n₂, zsmul_eq_mul, sub_eq_add_neg],
    tqftBraiding_intCast hN₁, tqftBraiding_intCast hN₂,
    tqftBraiding_intCast hM_pos, tqftBraiding_intCast hd₀_pos, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; rw [← mul_add, ← mul_add]; congr 1
  exact fusion_bilinear_alg hc0 hd0 hn10 hn20 hN1C hN2C hMeqC (by exact_mod_cast hcq)

/-- Exact characterization of `K⊥`: `x ∈ K⊥ ↔ x₁ ≡ x₂ (mod c)`. -/
theorem mem_fusionCommutant_iff {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) {p₁ p₂ : ℤ}
    (hcop₁ : Nat.Coprime p₁.natAbs N₁) (hcop₂ : Nat.Coprime p₂.natAbs N₂) (x : ZMod N₁ × ZMod N₂) :
    x ∈ fusionCommutant hN₁ hN₂ p₁ p₂ ↔
      ((x.1.val : ℕ) : ZMod (fusionCancel N₁ N₂ p₁ p₂)) = ((x.2.val : ℕ) : ZMod (fusionCancel N₁ N₂ p₁ p₂)) := by
  have : NeZero N₁ := ⟨by omega⟩; have : NeZero N₂ := ⟨by omega⟩
  rcases fusion_arith_spec hN₁ hN₂ hcop₁ hcop₂ with ⟨hc_pos, hc_g₀, _, _, _, _, _, _, hcq, _, _, _, hcop_cn2, _⟩
  rcases fusion_complex_scales hN₁ hN₂ hcop₁ hcop₂ with ⟨hc0, hd0, hn10, hn20, hN1C, hN2C, hMeqC⟩
  set g₀ := Nat.gcd N₁ N₂; set n₁ := N₁ / g₀; set n₂ := N₂ / g₀
  set c := fusionCancel N₁ N₂ p₁ p₂; set M := fusionOrder N₁ N₂ p₁ p₂; have : NeZero c := ⟨by omega⟩
  have hgen : x ∈ fusionCommutant hN₁ hN₂ p₁ p₂ ↔
      stackedBraiding2 N₁ N₂ p₁ p₂ x (((M : ℕ) : ZMod N₁), ((M : ℕ) : ZMod N₂)) = 1 := by
    refine ⟨fun hx => hx _ (AddSubgroup.mem_zmultiples _), fun h1 y hy => ?_⟩
    rcases hy with ⟨k, rfl⟩; rw [stackedBraiding2_symm]
    have hne : stackedBraiding2 N₁ N₂ p₁ p₂ (((M : ℕ) : ZMod N₁), ((M : ℕ) : ZMod N₂)) x ≠ 0 := by
      unfold stackedBraiding2 tqftBraiding zmodPhase; exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have hzsmul : ∀ m : ℤ, stackedBraiding2 N₁ N₂ p₁ p₂ (m • (((M : ℕ) : ZMod N₁), ((M : ℕ) : ZMod N₂))) x =
        (stackedBraiding2 N₁ N₂ p₁ p₂ (((M : ℕ) : ZMod N₁), ((M : ℕ) : ZMod N₂)) x) ^ m := fun m => by
      induction m using Int.induction_on with
      | zero => simp [stackedBraiding2, tqftBraiding, zmodPhase]
      | succ n ih => rw [add_zsmul, one_zsmul, stackedBraiding2_add_left hN₁ hN₂, ih, zpow_add_one₀ hne]
      | pred n ih =>
        rw [sub_zsmul, one_zsmul, sub_eq_add_neg, stackedBraiding2_add_left hN₁ hN₂,
          stackedBraiding2_neg_left hN₁ hN₂, ih, ← sub_eq_add_neg, zpow_sub_one₀ hne]
        congr 1; apply eq_inv_of_mul_eq_one_right
        rw [← stackedBraiding2_neg_left hN₁ hN₂, ← stackedBraiding2_add_left hN₁ hN₂, add_neg_cancel]
        simp [stackedBraiding2, tqftBraiding, zmodPhase]
    rw [hzsmul, stackedBraiding2_symm, h1, one_zpow]
  set u₁ : ℕ := x.1.val; set u₂ : ℕ := x.2.val
  have hphase : stackedBraiding2 N₁ N₂ p₁ p₂ x (((M : ℕ) : ZMod N₁), ((M : ℕ) : ZMod N₂)) =
      zmodPhase c ((p₁ * (n₂ : ℤ) * (u₁ : ℤ) + p₂ * (n₁ : ℤ) * (u₂ : ℤ) : ℤ) : ZMod c) := by
    unfold stackedBraiding2
    rw [show x.1 = ((u₁ : ℤ) : ZMod N₁) by simp [u₁], show x.2 = ((u₂ : ℤ) : ZMod N₂) by simp [u₂],
      show ((M : ℕ) : ZMod N₁) = ((M : ℤ) : ZMod N₁) by simp, show ((M : ℕ) : ZMod N₂) = ((M : ℤ) : ZMod N₂) by simp,
      tqftBraiding_intCast hN₁, tqftBraiding_intCast hN₂, zmodPhase_intCast hc_pos, ← Complex.exp_add]
    congr 1; push_cast; rw [← mul_add]; congr 1
    rw [← hN1C, ← hN2C, ← hMeqC]; field_simp [hc0, hd0, hn10, hn20]
  have hmod : ((p₁ * (n₂ : ℤ) * (u₁ : ℤ) + p₂ * (n₁ : ℤ) * (u₂ : ℤ) : ℤ) : ZMod c) =
      ((p₁ * (n₂ : ℤ) : ℤ) : ZMod c) * ((u₁ : ZMod c) - (u₂ : ZMod c)) := by
    have h0 : (p₁ : ZMod c) * (n₂ : ZMod c) + (p₂ : ZMod c) * (n₁ : ZMod c) = 0 := by
      simpa using (show ((p₁ * (n₂ : ℤ) + p₂ * (n₁ : ℤ) : ℤ) : ZMod c) = 0 by rw [← hcq]; simp)
    push_cast; linear_combination (u₂ : ZMod c) * h0
  have hu : IsUnit ((p₁ * (n₂ : ℤ) : ℤ) : ZMod c) := by
    rw [Int.cast_mul, Int.cast_natCast]
    exact (intCast_isUnit_of_coprime (hcop₁.coprime_dvd_right (dvd_trans hc_g₀ (Nat.gcd_dvd_left N₁ N₂)))).mul
      ((ZMod.isUnit_iff_coprime n₂ c).mpr hcop_cn2.symm)
  rw [hgen, hphase, zmodPhase_eq_one_iff' hc_pos, hmod, hu.mul_right_eq_zero, sub_eq_zero]

/-- **General Rational-Angle ABJ Fusion & Orthogonal Witt/Gauging Reduction Theorem:**
`K = ⟨(M, M)⟩` is isotropic of order `c`, `K⊥` has order `N₁ N₂ / c` containing `K`, `(1, 1)`, `v⊥`,
and `ZMod M × ZMod d₀ ≃+ K⊥ / K` factors the stacked braiding into `𝒜^{M, q} ⊠ 𝒜^{d₀, p₁ p₂ q}`. -/
theorem general_abj_fusion_braiding_reduction {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {p₁ p₂ : ℤ} (hcop₁ : Nat.Coprime p₁.natAbs N₁) (hcop₂ : Nat.Coprime p₂.natAbs N₂) :
    let c := fusionCancel N₁ N₂ p₁ p₂; let M := fusionOrder N₁ N₂ p₁ p₂
    let q := fusionNum N₁ N₂ p₁ p₂; let d₀ := fusionDecOrder N₁ N₂ p₁ p₂
    let K := fusionCondSubgroup N₁ N₂ p₁ p₂; let Kp := fusionCommutant hN₁ hN₂ p₁ p₂
    let v := fusionDecGen N₁ N₂ p₁ p₂
    Nat.card K = c ∧ K ≤ Kp ∧ (∀ x ∈ K, ∀ y ∈ K, stackedBraiding2 N₁ N₂ p₁ p₂ x y = 1) ∧
    (((1 : ZMod N₁), (1 : ZMod N₂)) ∈ Kp ∧ v ∈ Kp) ∧ Nat.card Kp = N₁ * N₂ / c ∧
    ∃ e : (ZMod M × ZMod d₀) ≃+ (Kp ⧸ K.addSubgroupOf Kp),
      (∀ a b : ℤ, ∀ hab : a • ((1 : ZMod N₁), (1 : ZMod N₂)) + b • v ∈ Kp,
        e ((a : ZMod M), (b : ZMod d₀)) =
          QuotientAddGroup.mk ⟨a • ((1 : ZMod N₁), (1 : ZMod N₂)) + b • v, hab⟩) ∧
      (∀ a b a' b' : ℤ,
        stackedBraiding2 N₁ N₂ p₁ p₂
          (a • ((1 : ZMod N₁), (1 : ZMod N₂)) + b • v) (a' • ((1 : ZMod N₁), (1 : ZMod N₂)) + b' • v) =
        tqftBraiding M q (a : ZMod M) (a' : ZMod M) * tqftBraiding d₀ (p₁ * p₂ * q) (b : ZMod d₀) (b' : ZMod d₀)) := by
  classical
  intro c M q d₀ K Kp v
  have : NeZero N₁ := ⟨by omega⟩; have : NeZero N₂ := ⟨by omega⟩
  rcases fusion_arith_spec hN₁ hN₂ hcop₁ hcop₂ with
    ⟨hc_pos, hc_g₀, _, hM_pos, hd₀_pos, hcM, hcd₀, hM_eq, hcq, hcop_qM, hcop_dec, _, hcop_cn2, _⟩
  have : NeZero c := ⟨by omega⟩; have : NeZero M := ⟨by omega⟩; have : NeZero d₀ := ⟨by omega⟩
  set g₀ := Nat.gcd N₁ N₂; set L := Nat.lcm N₁ N₂; set n₁ := N₁ / g₀; set n₂ := N₂ / g₀
  have hgn1 : g₀ * n₁ = N₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left N₁ N₂)
  have hgn2 : g₀ * n₂ = N₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right N₁ N₂)
  have hcN1 : c ∣ N₁ := dvd_trans hc_g₀ (Nat.gcd_dvd_left N₁ N₂)
  have hcN2 : c ∣ N₂ := dvd_trans hc_g₀ (Nat.gcd_dvd_right N₁ N₂)
  let homK_raw : ℤ →+ ZMod N₁ × ZMod N₂ :=
    { toFun := fun k => k • (((M : ℕ) : ZMod N₁), ((M : ℕ) : ZMod N₂))
      map_zero' := by simp, map_add' := fun a b => by apply Prod.ext <;> simp [zsmul_eq_mul, add_mul] }
  have hK_zero : homK_raw (c : ℤ) = 0 := by
    apply Prod.ext
    · change (c : ℤ) • ((M : ℕ) : ZMod N₁) = 0; rw [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, hcM]; exact (ZMod.natCast_eq_zero_iff L N₁).mpr (Nat.dvd_lcm_left N₁ N₂)
    · change (c : ℤ) • ((M : ℕ) : ZMod N₂) = 0; rw [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, hcM]; exact (ZMod.natCast_eq_zero_iff L N₂).mpr (Nat.dvd_lcm_right N₁ N₂)
  let homK : ZMod c →+ ZMod N₁ × ZMod N₂ := ZMod.lift c ⟨homK_raw, hK_zero⟩
  have hhomK_inj : Function.Injective homK := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have hxv : homK_raw (x.val : ℤ) = 0 := by
      have h1 : homK ((x.val : ℤ) : ZMod c) = homK_raw (x.val : ℤ) := ZMod.lift_coe c ⟨homK_raw, hK_zero⟩ (x.val : ℤ)
      rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h1; exact h1.symm.trans hx
    have hd1 : N₁ ∣ x.val * M := by
      have h := congrArg Prod.fst hxv; dsimp only [homK_raw, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
      rw [Prod.smul_fst, zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul] at h; exact (ZMod.natCast_eq_zero_iff _ N₁).mp h
    have hd2 : N₂ ∣ x.val * M := by
      have h := congrArg Prod.snd hxv; dsimp only [homK_raw, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
      rw [Prod.smul_snd, zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul] at h; exact (ZMod.natCast_eq_zero_iff _ N₂).mp h
    exact (ZMod.val_eq_zero x).mp (Nat.eq_zero_of_dvd_of_lt
      (Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < M) (hcM.symm ▸ Nat.lcm_dvd hd1 hd2)) (ZMod.val_lt x))
  have hhomK_range : homK.range = K := by
    ext y; refine ⟨fun ⟨x, hx⟩ => ⟨x.val, ?_⟩, fun ⟨k, hk⟩ => ⟨(k : ZMod c), hk ▸ ZMod.lift_coe c ⟨homK_raw, hK_zero⟩ k⟩⟩
    have h1 : homK ((x.val : ℤ) : ZMod c) = homK_raw (x.val : ℤ) := ZMod.lift_coe c ⟨homK_raw, hK_zero⟩ (x.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h1; exact h1.symm.trans hx
  have hcardK : Nat.card K = c := by
    rw [← hhomK_range, ← Nat.card_congr (Equiv.ofBijective homK.rangeRestrict
      ⟨fun _ _ h => hhomK_inj (congrArg Subtype.val h), homK.rangeRestrict_surjective⟩), Nat.card_eq_fintype_card, ZMod.card]
  let χK : (ZMod N₁ × ZMod N₂) →+ ZMod c :=
    (ZMod.castHom hcN1 (ZMod c)).toAddMonoidHom.comp (AddMonoidHom.fst _ _) -
    (ZMod.castHom hcN2 (ZMod c)).toAddMonoidHom.comp (AddMonoidHom.snd _ _)
  have hkerχ : χK.ker = Kp := by
    ext x; rw [AddMonoidHom.mem_ker, mem_fusionCommutant_iff hN₁ hN₂ hcop₁ hcop₂]
    have h1 : ZMod.castHom hcN1 (ZMod c) x.1 = ((x.1.val : ℕ) : ZMod c) := by have h := map_natCast (ZMod.castHom hcN1 (ZMod c)) x.1.val; rwa [ZMod.natCast_zmod_val] at h
    have h2 : ZMod.castHom hcN2 (ZMod c) x.2 = ((x.2.val : ℕ) : ZMod c) := by have h := map_natCast (ZMod.castHom hcN2 (ZMod c)) x.2.val; rwa [ZMod.natCast_zmod_val] at h
    change ZMod.castHom hcN1 (ZMod c) x.1 - ZMod.castHom hcN2 (ZMod c) x.2 = 0 ↔ _; rw [h1, h2, sub_eq_zero]
  have hχ_surj : Function.Surjective χK := fun z => ⟨((z.val : ZMod N₁), 0), by
    change ZMod.castHom hcN1 (ZMod c) ((z.val : ℕ) : ZMod N₁) - ZMod.castHom hcN2 (ZMod c) 0 = z
    rw [map_natCast, map_zero, sub_zero, ZMod.natCast_zmod_val]⟩
  have hcardKp : Nat.card Kp = N₁ * N₂ / c := by
    have hlag := AddSubgroup.card_mul_index χK.ker
    change Nat.card χK.ker * Nat.card ((ZMod N₁ × ZMod N₂) ⧸ χK.ker) = Nat.card (ZMod N₁ × ZMod N₂) at hlag
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective χK hχ_surj).toEquiv, hkerχ,
      Nat.card_eq_fintype_card (α := ZMod c), ZMod.card,
      Nat.card_eq_fintype_card (α := ZMod N₁ × ZMod N₂), Fintype.card_prod, ZMod.card, ZMod.card] at hlag
    rw [← hlag, Nat.mul_div_cancel _ hc_pos]
  have h11_mem : ((1 : ZMod N₁), (1 : ZMod N₂)) ∈ Kp := by
    rw [← hkerχ, AddMonoidHom.mem_ker]; change ZMod.castHom hcN1 (ZMod c) 1 - ZMod.castHom hcN2 (ZMod c) 1 = 0; rw [map_one, map_one, sub_self]
  have hK_le : K ≤ Kp := by
    rintro _ ⟨k, rfl⟩; rw [← hkerχ, AddMonoidHom.mem_ker]
    change ZMod.castHom hcN1 (ZMod c) (k • ((M : ℕ) : ZMod N₁)) - ZMod.castHom hcN2 (ZMod c) (k • ((M : ℕ) : ZMod N₂)) = 0
    simp only [zsmul_eq_mul, map_mul, map_intCast, map_natCast, sub_self]
  have hv_mem : v ∈ Kp := by
    rw [← hkerχ, AddMonoidHom.mem_ker]
    change ZMod.castHom hcN1 (ZMod c) ((p₂ * (n₁ : ℤ) : ℤ) : ZMod N₁) - ZMod.castHom hcN2 (ZMod c) ((-(p₁ * (n₂ : ℤ)) : ℤ) : ZMod N₂) = 0
    rw [map_intCast, map_intCast]; have h0 : ((p₁ * (n₂ : ℤ) + p₂ * (n₁ : ℤ) : ℤ) : ZMod c) = 0 := by rw [← hcq]; simp
    push_cast at h0 ⊢; linear_combination h0
  have hd0v_mem_K : (d₀ : ℤ) • v ∈ K := by
    rcases ((ZMod.isUnit_iff_coprime n₂ c).mpr hcop_cn2.symm) with ⟨u, hu⟩
    set k : ℤ := (((((u⁻¹ : (ZMod c)ˣ) : ZMod c) * (p₂ : ZMod c)).val : ℕ) : ℤ)
    have hk_mod : ((k * (n₂ : ℤ) - p₂ : ℤ) : ZMod c) = 0 := by
      have hkn : (k : ZMod c) * (n₂ : ZMod c) = (p₂ : ZMod c) := by
        simp only [k, Int.cast_natCast, ZMod.natCast_zmod_val, ← hu]
        rw [mul_assoc, mul_comm (p₂ : ZMod c), ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      push_cast; rw [hkn, sub_self]
    have hcdvd1 : (c : ℤ) ∣ (k * (n₂ : ℤ) - p₂) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ c).mp hk_mod
    have hcdvd2 : (c : ℤ) ∣ (k * (n₁ : ℤ) + p₁) := by
      have hmul : ((n₂ : ℤ) * (k * (n₁ : ℤ) + p₁) : ZMod c) = 0 := by
        have h1 : ((k * (n₂ : ℤ) : ℤ) : ZMod c) = (p₂ : ZMod c) := sub_eq_zero.mp (by simpa using hk_mod)
        have h0 : ((p₁ * (n₂ : ℤ) + p₂ * (n₁ : ℤ) : ℤ) : ZMod c) = 0 := by rw [← hcq]; simp
        push_cast at h1 h0 ⊢; linear_combination (n₁ : ZMod c) * h1 + h0
      have hu' : IsUnit ((n₂ : ℤ) : ZMod c) := by simpa using (ZMod.isUnit_iff_coprime n₂ c).mpr hcop_cn2.symm
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ c).mp ((hu'.mul_right_eq_zero).mp (by simpa [Int.cast_mul] using hmul))
    have hMZ : (M : ℤ) = (d₀ : ℤ) * (n₁ : ℤ) * (n₂ : ℤ) := by exact_mod_cast hM_eq
    refine ⟨k, Prod.ext ?_ ?_⟩
    · have hl : (k • (((M : ℕ) : ZMod N₁), ((M : ℕ) : ZMod N₂))).1 = ((k * (M : ℤ) : ℤ) : ZMod N₁) := by simp [zsmul_eq_mul]
      have hr : ((d₀ : ℤ) • v).1 = (((d₀ : ℤ) * (p₂ * (n₁ : ℤ)) : ℤ) : ZMod N₁) := by simp [v, fusionDecGen, g₀, n₁, zsmul_eq_mul]
      rcases hcdvd1 with ⟨t, ht⟩; have hN1Z : (N₁ : ℤ) = (c : ℤ) * (d₀ : ℤ) * (n₁ : ℤ) := by exact_mod_cast (by rw [← hcd₀] at hgn1; exact hgn1.symm)
      rw [hl, hr, ← sub_eq_zero, ← Int.cast_sub, show k * (M : ℤ) - (d₀ : ℤ) * (p₂ * (n₁ : ℤ)) = (N₁ : ℤ) * t by rw [hMZ, hN1Z]; linear_combination (d₀ : ℤ) * (n₁ : ℤ) * ht]; simp
    · have hl : (k • (((M : ℕ) : ZMod N₁), ((M : ℕ) : ZMod N₂))).2 = ((k * (M : ℤ) : ℤ) : ZMod N₂) := by simp [zsmul_eq_mul]
      have hr : ((d₀ : ℤ) • v).2 = (((d₀ : ℤ) * (-(p₁ * (n₂ : ℤ))) : ℤ) : ZMod N₂) := by simp [v, fusionDecGen, g₀, n₂, zsmul_eq_mul]
      rcases hcdvd2 with ⟨t, ht⟩; have hN2Z : (N₂ : ℤ) = (c : ℤ) * (d₀ : ℤ) * (n₂ : ℤ) := by exact_mod_cast (by rw [← hcd₀] at hgn2; exact hgn2.symm)
      rw [hl, hr, ← sub_eq_zero, ← Int.cast_sub, show k * (M : ℤ) - (d₀ : ℤ) * (-(p₁ * (n₂ : ℤ))) = (N₂ : ℤ) * t by rw [hMZ, hN2Z]; linear_combination (d₀ : ℤ) * (n₂ : ℤ) * ht]; simp
  let qmap := QuotientAddGroup.mk' (K.addSubgroupOf Kp)
  let mkHom (w : ZMod N₁ × ZMod N₂) (hw : w ∈ Kp) : ℤ →+ (Kp ⧸ K.addSubgroupOf Kp) :=
    { toFun := fun a => qmap ⟨a • w, Kp.zsmul_mem hw a⟩
      map_zero' := by change qmap ⟨0 • w, _⟩ = 0; rw [show (⟨0 • w, Kp.zsmul_mem hw 0⟩ : Kp) = 0 from Subtype.ext (zero_zsmul w), map_zero]
      map_add' := fun a b => by rw [← map_add]; congr 1; exact Subtype.ext (add_zsmul w a b) }
  have hf1_zero : mkHom (1, 1) h11_mem (M : ℤ) = 0 := by
    change QuotientAddGroup.mk (⟨(M : ℤ) • ((1 : ZMod N₁), (1 : ZMod N₂)), Kp.zsmul_mem h11_mem M⟩ : Kp) = 0
    rw [QuotientAddGroup.eq_zero_iff]; refine ⟨1, ?_⟩; apply Prod.ext <;> simp [zsmul_eq_mul, M]
  have hf2_zero : mkHom v hv_mem (d₀ : ℤ) = 0 := by
    change QuotientAddGroup.mk (⟨(d₀ : ℤ) • v, Kp.zsmul_mem hv_mem d₀⟩ : Kp) = 0; rw [QuotientAddGroup.eq_zero_iff]; exact hd0v_mem_K
  let f1 := ZMod.lift M ⟨mkHom (1, 1) h11_mem, hf1_zero⟩
  let f2 := ZMod.lift d₀ ⟨mkHom v hv_mem, hf2_zero⟩
  let f : (ZMod M × ZMod d₀) →+ (Kp ⧸ K.addSubgroupOf Kp) := f1.comp (AddMonoidHom.fst _ _) + f2.comp (AddMonoidHom.snd _ _)
  have hf_eval : ∀ a b : ℤ, ∀ hab : a • ((1 : ZMod N₁), (1 : ZMod N₂)) + b • v ∈ Kp,
      f ((a : ZMod M), (b : ZMod d₀)) = QuotientAddGroup.mk ⟨a • ((1 : ZMod N₁), (1 : ZMod N₂)) + b • v, hab⟩ := fun a b hab => by
    change f1 (a : ZMod M) + f2 (b : ZMod d₀) = _
    rw [ZMod.lift_coe M ⟨mkHom (1, 1) h11_mem, hf1_zero⟩ a, ZMod.lift_coe d₀ ⟨mkHom v hv_mem, hf2_zero⟩ b]; rfl
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]; rintro ⟨a, b⟩ hab
    have hmem : (a.val : ℤ) • ((1 : ZMod N₁), (1 : ZMod N₂)) + (b.val : ℤ) • v ∈ K := by
      have hab' := Kp.add_mem (Kp.zsmul_mem h11_mem (a.val : ℤ)) (Kp.zsmul_mem hv_mem (b.val : ℤ))
      have h1 := hf_eval a.val b.val hab'; simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h1
      rw [h1] at hab; exact (QuotientAddGroup.eq_zero_iff (⟨_, hab'⟩ : Kp)).mp hab
    have hbraid1 : tqftBraiding M q a 1 = 1 := by
      have h := h11_mem _ hmem; rw [stackedBraiding2_symm] at h
      have hbas := stackedBraiding2_basis hN₁ hN₂ hcop₁ hcop₂ a.val b.val 1 0; dsimp only at hbas
      rw [one_zsmul, zero_zsmul, add_zero, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one, Int.cast_zero,
        show tqftBraiding d₀ (p₁ * p₂ * q) ((b.val : ℤ) : ZMod d₀) 0 = 1 by simp [tqftBraiding, zmodPhase], mul_one] at hbas
      exact hbas.symm.trans h
    have hbraid2 : tqftBraiding d₀ (p₁ * p₂ * q) b 1 = 1 := by
      have h := hv_mem _ hmem; rw [stackedBraiding2_symm] at h
      have hbas := stackedBraiding2_basis hN₁ hN₂ hcop₁ hcop₂ a.val b.val 0 1; dsimp only at hbas
      rw [zero_zsmul, one_zsmul, zero_add, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_zero, Int.cast_one,
        show tqftBraiding M q a 0 = 1 by simp [tqftBraiding, zmodPhase], one_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at hbas
      exact hbas.symm.trans h
    exact Prod.ext
      (((intCast_isUnit_of_coprime hcop_qM).mul_right_eq_zero).mp ((zmodPhase_eq_one_iff' hM_pos _).mp (by simpa [tqftBraiding] using hbraid1)))
      (((intCast_isUnit_of_coprime hcop_dec).mul_right_eq_zero).mp ((zmodPhase_eq_one_iff' hd₀_pos _).mp (by simpa [tqftBraiding, Int.cast_mul] using hbraid2)))
  have hcard_quot : Nat.card (Kp ⧸ K.addSubgroupOf Kp) = M * d₀ := by
    have hlag := AddSubgroup.card_mul_index (K.addSubgroupOf Kp)
    change Nat.card (K.addSubgroupOf Kp) * Nat.card (Kp ⧸ K.addSubgroupOf Kp) = Nat.card Kp at hlag
    have heqK : K.addSubgroupOf Kp ≃ K := ⟨fun x => ⟨x.1.1, x.2⟩, fun y => ⟨⟨y.1, hK_le y.2⟩, y.2⟩, fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    rw [Nat.card_congr heqK, hcardK, hcardKp] at hlag; apply Nat.eq_of_mul_eq_mul_left hc_pos; rw [hlag]
    have hprod : N₁ * N₂ = c * (c * (M * d₀)) := by
      calc N₁ * N₂ = (g₀ * n₁) * (g₀ * n₂) := by rw [hgn1, hgn2]
        _ = (c * d₀ * n₁) * (c * d₀ * n₂) := by rw [hcd₀]
        _ = c * (c * ((d₀ * n₁ * n₂) * d₀)) := by ring
        _ = c * (c * (M * d₀)) := by rw [← hM_eq]
    rw [hprod, Nat.mul_div_cancel_left _ hc_pos]
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_quot,
      Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card]⟩
  exact ⟨hcardK, hK_le, fun x hx y hy => hK_le hx y hy, ⟨h11_mem, hv_mem⟩, hcardKp,
    ⟨AddEquiv.ofBijective f hf_bij, hf_eval, stackedBraiding2_basis hN₁ hN₂ hcop₁ hcop₂⟩⟩

/-- **Exact Bosonic Spin Criterion & Spin Reduction for General Fusion `𝒟_{p₁/N₁} × 𝒟_{p₂/N₂}`:**
`K = ⟨(M, M)⟩` is strictly bosonic (`∀ y ∈ K, θ_stack(y) = 1`) iff `Even (qB * M)`, in which case
the stacked spin is `K`-invariant on `K⊥` and factors as `unifiedTheta M qB a * unifiedTheta d₀ (pB₁ pB₂ qB) b`. -/
theorem general_abj_fusion_spin_reduction {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {p₁ p₂ : ℤ} (hcop₁ : Nat.Coprime p₁.natAbs N₁) (hcop₂ : Nat.Coprime p₂.natAbs N₂) :
    let M := fusionOrder N₁ N₂ p₁ p₂; let d₀ := fusionDecOrder N₁ N₂ p₁ p₂
    let qB := fusionBosonicNum N₁ N₂ p₁ p₂; let pB₁ := bosonicLevel N₁ p₁; let pB₂ := bosonicLevel N₂ p₂
    let K := fusionCondSubgroup N₁ N₂ p₁ p₂; let Kp := fusionCommutant hN₁ hN₂ p₁ p₂
    let v := fusionDecGen N₁ N₂ p₁ p₂
    ((∀ y ∈ K, stackedTheta2 N₁ N₂ p₁ p₂ y = 1) ↔ Even (qB * (M : ℤ))) ∧
    (Even (qB * (M : ℤ)) →
      (∀ x ∈ Kp, ∀ y ∈ K, stackedTheta2 N₁ N₂ p₁ p₂ (x + y) = stackedTheta2 N₁ N₂ p₁ p₂ x) ∧
      (∀ a b : ℤ,
        stackedTheta2 N₁ N₂ p₁ p₂ (a • ((1 : ZMod N₁), (1 : ZMod N₂)) + b • v) =
          unifiedTheta M qB (a : ZMod M) * unifiedTheta d₀ (pB₁ * pB₂ * qB) (b : ZMod d₀))) := by
  intro M d₀ qB pB₁ pB₂ K Kp v
  have : NeZero N₁ := ⟨by omega⟩; have : NeZero N₂ := ⟨by omega⟩
  rcases fusion_arith_spec hN₁ hN₂ hcop₁ hcop₂ with ⟨_, _, hc_L, hM_pos, hd₀_pos, _, hcd₀, hM_eq, hcq, _, _, _, _, _⟩
  rcases fusion_complex_scales hN₁ hN₂ hcop₁ hcop₂ with ⟨hc0, hd0, hn10, hn20, hN1C, hN2C, hMeqC⟩
  set g₀ := Nat.gcd N₁ N₂; set L := Nat.lcm N₁ N₂; set n₁ := N₁ / g₀; set n₂ := N₂ / g₀; set c := fusionCancel N₁ N₂ p₁ p₂
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left N₂ (by omega : 0 < N₁)
  have hgn1 : g₀ * n₁ = N₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left N₁ N₂)
  have hgn2 : g₀ * n₂ = N₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right N₁ N₂)
  have hL_eq : L = g₀ * (n₁ * n₂) := Nat.eq_of_mul_eq_mul_left hg₀_pos (by
    calc g₀ * L = N₁ * N₂ := Nat.gcd_mul_lcm N₁ N₂
      _ = (g₀ * n₁) * (g₀ * n₂) := by rw [hgn1, hgn2]
      _ = g₀ * (g₀ * (n₁ * n₂)) := by ring)
  have hL1Z : (N₁ : ℤ) * (n₂ : ℤ) = (L : ℤ) := by exact_mod_cast (by rw [hL_eq, ← hgn1]; ring : N₁ * n₂ = L)
  have hL2Z : (N₂ : ℤ) * (n₁ : ℤ) = (L : ℤ) := by exact_mod_cast (by rw [hL_eq, ← hgn2]; ring : N₂ * n₁ = L)
  have hcqB : (c : ℤ) * qB = pB₁ * (n₂ : ℤ) + pB₂ * (n₁ : ℤ) := by
    apply Int.mul_ediv_cancel'
    have hdiff : ∀ (A B : ℕ) (r : ℤ), (A : ℤ) * (B : ℤ) = (L : ℤ) → (c : ℤ) ∣ (bosonicLevel A r - r) * (B : ℤ) := by
      intro A B r hAB; unfold bosonicLevel; split_ifs
      · simp
      · rw [show (r + (A : ℤ) - r) * (B : ℤ) = (L : ℤ) by linarith [hAB]]; exact Int.ofNat_dvd.mpr hc_L
    rw [show pB₁ * (n₂ : ℤ) + pB₂ * (n₁ : ℤ) =
      (p₁ * (n₂ : ℤ) + p₂ * (n₁ : ℤ)) + (pB₁ - p₁) * (n₂ : ℤ) + (pB₂ - p₂) * (n₁ : ℤ) by ring]
    exact dvd_add (dvd_add ⟨fusionNum N₁ N₂ p₁ p₂, hcq.symm⟩ (hdiff N₁ n₂ p₁ hL1Z)) (hdiff N₂ n₁ p₂ hL2Z)
  have hcqBC : (c : ℂ) * (qB : ℂ) = (pB₁ : ℂ) * (n₂ : ℂ) + (pB₂ : ℂ) * (n₁ : ℂ) := by exact_mod_cast hcqB
  have hK_theta : ∀ k : ℤ, stackedTheta2 N₁ N₂ p₁ p₂ (k • (((M : ℕ) : ZMod N₁), ((M : ℕ) : ZMod N₂))) =
      Complex.exp (Real.pi * Complex.I * ((qB * (M : ℤ) * k ^ 2 : ℤ) : ℂ)) := fun k => by
    unfold stackedTheta2
    rw [show (k • (((M : ℕ) : ZMod N₁), ((M : ℕ) : ZMod N₂))).1 = ((k * (M : ℤ) : ℤ) : ZMod N₁) by simp [zsmul_eq_mul],
      show (k • (((M : ℕ) : ZMod N₁), ((M : ℕ) : ZMod N₂))).2 = ((k * (M : ℤ) : ℤ) : ZMod N₂) by simp [zsmul_eq_mul],
      unifiedTheta_intCast_eq_exp hN₁, unifiedTheta_intCast_eq_exp hN₂, ← Complex.exp_add]
    congr 1; push_cast
    have hkey := fusion_bilinear_alg hc0 hd0 hn10 hn20 hN1C hN2C hMeqC hcqBC (a := (k : ℂ) * (M : ℂ)) (b := 0) (a' := (k : ℂ) * (M : ℂ)) (b' := 0)
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkey' : (pB₁ : ℂ) * ((k : ℂ) * (M : ℂ)) ^ 2 / (N₁ : ℂ) + (pB₂ : ℂ) * ((k : ℂ) * (M : ℂ)) ^ 2 / (N₂ : ℂ) = (qB : ℂ) * (M : ℂ) * (k : ℂ) ^ 2 :=
      (by simpa [zero_mul, add_zero, sub_zero, sq, mul_assoc] using hkey : _ = (qB : ℂ) * ((k : ℂ) * (M : ℂ)) * ((k : ℂ) * (M : ℂ)) / (M : ℂ)).trans (by field_simp [hM0])
    linear_combination Real.pi * Complex.I * hkey'
  have hiff : (∀ y ∈ K, stackedTheta2 N₁ N₂ p₁ p₂ y = 1) ↔ Even (qB * (M : ℤ)) := by
    refine ⟨fun hbos => ?_, ?_⟩
    · have h1' := hbos _ (AddSubgroup.mem_zmultiples _); have h1'' := hK_theta 1
      simp only [one_zsmul, one_pow, mul_one] at h1''; rw [h1''] at h1'
      rcases Complex.exp_eq_one_iff.mp h1' with ⟨m, hm⟩
      have hpiI : (Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
      exact ⟨m, by exact_mod_cast (mul_left_cancel₀ hpiI (by push_cast at hm ⊢; linear_combination hm) : ((qB * (M : ℤ) : ℤ) : ℂ) = ((m + m : ℤ) : ℂ))⟩
    · rintro ⟨m, hm⟩ _ ⟨k, rfl⟩
      rw [hK_theta k, show qB * (M : ℤ) * k ^ 2 = (m * k ^ 2) * 2 by linear_combination k ^ 2 * hm]
      push_cast; rw [show Real.pi * Complex.I * ((m : ℂ) * (k : ℂ) ^ 2 * 2) = ((m * k ^ 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
  refine ⟨hiff, fun hev => ⟨fun x hx y hy => by rw [stackedTheta2_add hN₁ hN₂, hiff.mpr hev y hy, hx y hy, mul_one, mul_one], fun a b => ?_⟩⟩
  have hev_dec : Even ((d₀ : ℤ) * (pB₁ * pB₂ * qB)) := by
    by_contra hnot; have hodd_all := Int.not_even_iff_odd.mp hnot
    have hodd_d₀ : Odd d₀ := int_odd_natCast_iff.mp (Int.odd_mul.mp hodd_all).1
    have hodd_prod := (Int.odd_mul.mp hodd_all).2; have hodd_qB : Odd qB := (Int.odd_mul.mp hodd_prod).2
    have hodd_pB₁ : Odd pB₁ := (Int.odd_mul.mp (Int.odd_mul.mp hodd_prod).1).1
    have hodd_pB₂ : Odd pB₂ := (Int.odd_mul.mp (Int.odd_mul.mp hodd_prod).1).2
    have hev_M : Even M := int_even_natCast_iff.mp ((Int.even_mul.mp hev).resolve_left (Int.not_even_iff_odd.mpr hodd_qB))
    have hev_n12 : Even (n₁ * n₂) := (Nat.even_mul.mp (by rw [← mul_assoc, ← hM_eq]; exact hev_M : Even (d₀ * (n₁ * n₂)))).resolve_left (Nat.not_even_iff_odd.mpr hodd_d₀)
    have h2_not_both : ¬ (Even n₁ ∧ Even n₂) := fun ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ => by
      have := Nat.dvd_gcd (⟨r₁, by omega⟩ : 2 ∣ n₁) (⟨r₂, by omega⟩ : 2 ∣ n₂); rw [(Nat.coprime_div_gcd_div_gcd hg₀_pos).gcd_eq_one] at this; omega
    have hev_N1 : Even N₁ := int_even_natCast_iff.mp ((Int.even_mul.mp (bosonicLevel_even_prod N₁ p₁)).resolve_right (Int.not_even_iff_odd.mpr hodd_pB₁))
    have hev_N2 : Even N₂ := int_even_natCast_iff.mp ((Int.even_mul.mp (bosonicLevel_even_prod N₂ p₂)).resolve_right (Int.not_even_iff_odd.mpr hodd_pB₂))
    have hev_g₀ : Even g₀ := by
      rcases Nat.even_mul.mp hev_n12 with hn1 | hn2
      · rw [← hgn2] at hev_N2; exact (Nat.even_mul.mp hev_N2).resolve_right (fun hn2 => h2_not_both ⟨hn1, hn2⟩)
      · rw [← hgn1] at hev_N1; exact (Nat.even_mul.mp hev_N1).resolve_right (fun hn1 => h2_not_both ⟨hn1, hn2⟩)
    have hev_c : Even c := by rw [← hcd₀] at hev_g₀; exact (Nat.even_mul.mp hev_g₀).resolve_right (Nat.not_even_iff_odd.mpr hodd_d₀)
    have hev_cq : Even (pB₁ * (n₂ : ℤ) + pB₂ * (n₁ : ℤ)) := hcqB ▸ (int_even_natCast_iff.mpr hev_c).mul_right qB
    rcases Nat.even_mul.mp hev_n12 with hn1 | hn2
    · exact (Int.not_even_iff_odd.mpr ((hodd_pB₁.mul (int_odd_natCast_iff.mpr (Nat.not_even_iff_odd.mp fun hn2 => h2_not_both ⟨hn1, hn2⟩))).add_even ((int_even_natCast_iff.mpr hn1).mul_left pB₂))) hev_cq
    · rw [add_comm] at hev_cq; exact (Int.not_even_iff_odd.mpr ((hodd_pB₂.mul (int_odd_natCast_iff.mpr (Nat.not_even_iff_odd.mp fun hn1 => h2_not_both ⟨hn1, hn2⟩))).add_even ((int_even_natCast_iff.mpr hn2).mul_left pB₁))) hev_cq
  have hv_eq : v = (((pB₂ * (n₁ : ℤ) : ℤ) : ZMod N₁), ((-(pB₁ * (n₂ : ℤ)) : ℤ) : ZMod N₂)) := by
    apply Prod.ext
    · change ((p₂ * (n₁ : ℤ) : ℤ) : ZMod N₁) = ((pB₂ * (n₁ : ℤ) : ℤ) : ZMod N₁)
      rw [← sub_eq_zero, ← Int.cast_sub]; dsimp only [pB₂]; unfold bosonicLevel; split_ifs
      · simp
      · rw [show p₂ * (n₁ : ℤ) - (p₂ + (N₂ : ℤ)) * (n₁ : ℤ) = -(L : ℤ) by linarith [hL2Z], Int.cast_neg, Int.cast_natCast, neg_eq_zero]; exact (ZMod.natCast_eq_zero_iff L N₁).mpr (Nat.dvd_lcm_left N₁ N₂)
    · change ((-(p₁ * (n₂ : ℤ)) : ℤ) : ZMod N₂) = ((-(pB₁ * (n₂ : ℤ)) : ℤ) : ZMod N₂)
      rw [← sub_eq_zero, ← Int.cast_sub]; dsimp only [pB₁]; unfold bosonicLevel; split_ifs
      · simp
      · rw [show -(p₁ * (n₂ : ℤ)) - -((p₁ + (N₁ : ℤ)) * (n₂ : ℤ)) = (L : ℤ) by linarith [hL1Z], Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff L N₂).mpr (Nat.dvd_lcm_right N₁ N₂)
  unfold stackedTheta2
  rw [hv_eq,
    show (a • ((1 : ZMod N₁), (1 : ZMod N₂)) + b • (((pB₂ * (n₁ : ℤ) : ℤ) : ZMod N₁), ((-(pB₁ * (n₂ : ℤ)) : ℤ) : ZMod N₂))).1 = ((a + b * (pB₂ * (n₁ : ℤ)) : ℤ) : ZMod N₁) by simp [zsmul_eq_mul],
    show (a • ((1 : ZMod N₁), (1 : ZMod N₂)) + b • (((pB₂ * (n₁ : ℤ) : ℤ) : ZMod N₁), ((-(pB₁ * (n₂ : ℤ)) : ℤ) : ZMod N₂))).2 = ((a - b * (pB₁ * (n₂ : ℤ)) : ℤ) : ZMod N₂) by simp [zsmul_eq_mul, sub_eq_add_neg],
    unifiedTheta_intCast_eq_exp hN₁, unifiedTheta_intCast_eq_exp hN₂, unifiedTheta_intCast_eq_exp hM_pos, unifiedTheta_intCast_eq_exp hd₀_pos,
    bosonicLevel_eq_self_of_even_prod (M := M) (p := qB) (by simpa [mul_comm] using hev),
    bosonicLevel_eq_self_of_even_prod (M := d₀) (p := pB₁ * pB₂ * qB) hev_dec, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast
  have hkey := fusion_bilinear_alg hc0 hd0 hn10 hn20 hN1C hN2C hMeqC hcqBC (a := (a : ℂ)) (b := (b : ℂ)) (a' := (a : ℂ)) (b' := (b : ℂ))
  have hkey' : (pB₁ : ℂ) * ((a : ℂ) + (b : ℂ) * ((pB₂ : ℂ) * (n₁ : ℂ))) ^ 2 / (N₁ : ℂ) + (pB₂ : ℂ) * ((a : ℂ) - (b : ℂ) * ((pB₁ : ℂ) * (n₂ : ℂ))) ^ 2 / (N₂ : ℂ) =
      (qB : ℂ) * (a : ℂ) ^ 2 / (M : ℂ) + (pB₁ : ℂ) * (pB₂ : ℂ) * (qB : ℂ) * (b : ℂ) ^ 2 / (d₀ : ℂ) := by simpa [sq, mul_assoc] using hkey
  change Real.pi * Complex.I * (pB₁ : ℂ) * ((a : ℂ) + (b : ℂ) * ((pB₂ : ℂ) * (n₁ : ℂ))) ^ 2 / (N₁ : ℂ) +
    Real.pi * Complex.I * (pB₂ : ℂ) * ((a : ℂ) - (b : ℂ) * ((pB₁ : ℂ) * (n₂ : ℂ))) ^ 2 / (N₂ : ℂ) = _
  linear_combination Real.pi * Complex.I * hkey'

end EverythingIsALie.GeneralizedSymmetries.ABJDefects4D
