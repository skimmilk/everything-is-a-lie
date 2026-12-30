/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.NelsonEstimate
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.GaussianConditioning

/-!
# Discrete Torus `T²_{L,δ}` Fourier Basis, Eigenvalues, and Discrete Parseval/Bessel Bounds

Constructs the discrete Fourier basis and spectral theory of the massive 2D lattice Laplacian
`-Δ_δ + m²` on the periodic discrete torus `T²_{L,δ} = (Fin N × Fin N)` with lattice spacing
`δ = L / N` (`L > 0`, `m > 0`, `N ≥ 1`):

1. **Centered wavevectors and real orthonormal basis (`latFreq2D`, `negMod`, `latBasis`):**
   defines `latFreq2D N` of cardinality `N²`, the modulo-`N` conjugation involution `negMod N`
   (handling both odd `N` and even `N` with Nyquist modes), and the real orthonormal basis
   `latBasis N k x` with `|latBasis N k x| ≤ √2` and exact opposite-mode cosine pairing.
2. **Uniform-in-`δ` spectral dominance (`latTorusEig_ge_continuum`, `latTorusEig_inv_le_modeWeight`):**
   proves `4 δ⁻² (sin²(π k₁/N) + sin²(π k₂/N)) + m² ≥ (4 / π²) ((2π/L)² (k₁² + k₂²)) + m²` for all
   `k ∈ latFreq2D N`, yielding the `N`-independent logarithmic UV variance bound `latVar_le_log`.
3. **Discrete Parseval and shifted Bessel inequality (`sum_latFHat_norm_sq_eq`, `lat_bessel_shift`):**
   proves `∑_{k ∈ S} ‖latFHat N f (k + h)‖² ≤ N⁻² ∑_x (f x)²` for every `S ⊆ latFreq2D N` and
   every momentum shift `h : ℤ × ℤ`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology
open SymmetryPhysics.YangMills2D.WhiteNoise

noncomputable section

/-! ### 1. Centered Discrete Fourier Wavevectors, Involution, and Real Orthonormal Basis -/

/-- Centered 1D discrete Fourier wavevectors `[-⌊N/2⌋, N - ⌊N/2⌋) ⊆ ℤ` of cardinality `N`. -/
def latFreq1D (N : ℕ) : Finset ℤ :=
  Finset.Ico (-((N / 2 : ℕ) : ℤ)) (((N - N / 2 : ℕ) : ℤ))

/-- Centered 2D discrete Fourier wavevectors on `T²_{L,δ}` of cardinality `N²`. -/
def latFreq2D (N : ℕ) : Finset (ℤ × ℤ) :=
  latFreq1D N ×ˢ latFreq1D N

theorem latFreq1D_card (N : ℕ) : (latFreq1D N).card = N := by
  unfold latFreq1D; rw [Int.card_Ico]; omega

theorem latFreq2D_card (N : ℕ) : (latFreq2D N).card = N ^ 2 := by
  unfold latFreq2D; rw [Finset.card_product, latFreq1D_card, sq]

theorem zero_mem_latFreq1D {N : ℕ} (hN : 1 ≤ N) : (0 : ℤ) ∈ latFreq1D N := by
  simp only [latFreq1D, Finset.mem_Ico]; omega

theorem zero_mem_latFreq2D {N : ℕ} (hN : 1 ≤ N) : ((0, 0) : ℤ × ℤ) ∈ latFreq2D N :=
  Finset.mem_product.mpr ⟨zero_mem_latFreq1D hN, zero_mem_latFreq1D hN⟩

theorem latFreq2D_subset_box2D (N : ℕ) : latFreq2D N ⊆ box2D N := by
  intro k hk
  simp only [latFreq2D, latFreq1D, box2D, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hk ⊢
  omega

theorem abs_le_half_of_mem_latFreq1D {N : ℕ} {a : ℤ} (ha : a ∈ latFreq1D N) :
    |(a : ℝ)| ≤ (N : ℝ) / 2 := by
  simp only [latFreq1D, Finset.mem_Ico] at ha
  have h1 : -((N : ℝ) / 2) ≤ (a : ℝ) := by
    have hleR : 2 * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : (2 * (N / 2) : ℤ) ≤ (N : ℤ))
    have haR : -((N / 2 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
    linarith
  have h2 : (a : ℝ) ≤ (N : ℝ) / 2 := by
    have hleR : 2 * (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * a ≤ (N : ℤ))
    linarith
  exact abs_le.mpr ⟨h1, h2⟩

/-- Negation modulo `N` acting as an involution on `latFreq1D N` (fixing the Nyquist mode `-N/2`
when `N` is even). -/
def negMod1D (N : ℕ) (a : ℤ) : ℤ :=
  if a = -((N / 2 : ℕ) : ℤ) ∧ N % 2 = 0 then a else -a

/-- Negation modulo `N` acting as an involution on `latFreq2D N`. -/
def negMod (N : ℕ) (k : ℤ × ℤ) : ℤ × ℤ :=
  (negMod1D N k.1, negMod1D N k.2)

theorem negMod1D_mem_latFreq1D {N : ℕ} {a : ℤ} (ha : a ∈ latFreq1D N) :
    negMod1D N a ∈ latFreq1D N := by
  simp only [latFreq1D, Finset.mem_Ico] at ha ⊢
  unfold negMod1D; split_ifs <;> omega

theorem negMod_mem_latFreq2D {N : ℕ} {k : ℤ × ℤ} (hk : k ∈ latFreq2D N) :
    negMod N k ∈ latFreq2D N := by
  simp only [latFreq2D, Finset.mem_product] at hk ⊢
  exact ⟨negMod1D_mem_latFreq1D hk.1, negMod1D_mem_latFreq1D hk.2⟩

theorem negMod1D_negMod1D {N : ℕ} {a : ℤ} (ha : a ∈ latFreq1D N) :
    negMod1D N (negMod1D N a) = a := by
  simp only [latFreq1D, Finset.mem_Ico] at ha
  unfold negMod1D
  by_cases h : a = -((N / 2 : ℕ) : ℤ) ∧ N % 2 = 0
  · simp [h]
  · rw [if_neg h, if_neg (by omega), neg_neg]

theorem negMod_negMod {N : ℕ} {k : ℤ × ℤ} (hk : k ∈ latFreq2D N) :
    negMod N (negMod N k) = k :=
  Prod.ext (negMod1D_negMod1D (Finset.mem_product.mp hk).1)
    (negMod1D_negMod1D (Finset.mem_product.mp hk).2)

theorem negMod1D_add_dvd (N : ℕ) (a : ℤ) : (N : ℤ) ∣ negMod1D N a + a := by
  unfold negMod1D; split_ifs with h
  · refine ⟨-1, ?_⟩; omega
  · simp

theorem negMod1D_abs (N : ℕ) (a : ℤ) : |negMod1D N a| = |a| := by
  unfold negMod1D; split_ifs <;> simp

theorem negMod_mem_box2D {N K : ℕ} {k : ℤ × ℤ} (hk : k ∈ box2D K) :
    negMod N k ∈ box2D K := by
  simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢
  have h1 : |negMod1D N k.1| ≤ (K : ℤ) := by rw [negMod1D_abs]; exact abs_le.mpr hk.1
  have h2 : |negMod1D N k.2| ≤ (K : ℤ) := by rw [negMod1D_abs]; exact abs_le.mpr hk.2
  exact ⟨abs_le.mp h1, abs_le.mp h2⟩

/-- Strict lexicographic positive half of non-self-conjugate discrete modes in `latFreq2D N`. -/
def isPosLatMode (N : ℕ) (k : ℤ × ℤ) : Prop :=
  (negMod N k).1 < k.1 ∨ ((negMod N k).1 = k.1 ∧ (negMod N k).2 < k.2)

instance (N : ℕ) : DecidablePred (isPosLatMode N) := fun _ => inferInstanceAs (Decidable (_ ∨ _))

theorem isPosLatMode_trichotomy {N : ℕ} {k : ℤ × ℤ} (hk : k ∈ latFreq2D N) :
    (negMod N k = k ∧ ¬ isPosLatMode N k ∧ ¬ isPosLatMode N (negMod N k)) ∨
    (isPosLatMode N k ∧ ¬ isPosLatMode N (negMod N k)) ∨
    (¬ isPosLatMode N k ∧ isPosLatMode N (negMod N k)) := by
  have hnn : negMod N (negMod N k) = k := negMod_negMod hk
  rcases lt_trichotomy (negMod N k).1 k.1 with h1 | h1 | h1
  · right; left; exact ⟨Or.inl h1, by unfold isPosLatMode; rw [hnn]; omega⟩
  · rcases lt_trichotomy (negMod N k).2 k.2 with h2 | h2 | h2
    · right; left; exact ⟨Or.inr ⟨h1, h2⟩, by unfold isPosLatMode; rw [hnn]; omega⟩
    · left; refine ⟨Prod.ext h1 h2, by unfold isPosLatMode; omega, by unfold isPosLatMode; rw [hnn]; omega⟩
    · right; right; exact ⟨by unfold isPosLatMode; omega, by unfold isPosLatMode; rw [hnn]; exact Or.inr ⟨h1.symm, h2⟩⟩
  · right; right; exact ⟨by unfold isPosLatMode; omega, by unfold isPosLatMode; rw [hnn]; exact Or.inl h1⟩

/-- Discrete Fourier phase `2π (k₁ x₁ + k₂ x₂) / N`. -/
def latPhase (N : ℕ) (k : ℤ × ℤ) (x : Fin N × Fin N) : ℝ :=
  2 * Real.pi * ((k.1 : ℝ) * (x.1.1 : ℝ) + (k.2 : ℝ) * (x.2.1 : ℝ)) / (N : ℝ)

/-- Real orthonormal discrete Fourier basis on `Fin N × Fin N` normalized so that
`N⁻² ∑_x latBasis N k x * latBasis N l x = δ_{k, l}`. -/
def latBasis (N : ℕ) (k : ℤ × ℤ) (x : Fin N × Fin N) : ℝ :=
  if isPosLatMode N k then Real.sqrt 2 * Real.cos (latPhase N k x)
  else if isPosLatMode N (negMod N k) then Real.sqrt 2 * Real.sin (latPhase N (negMod N k) x)
  else Real.cos (latPhase N k x)

theorem abs_latBasis_le (N : ℕ) (k : ℤ × ℤ) (x : Fin N × Fin N) :
    |latBasis N k x| ≤ Real.sqrt 2 := by
  unfold latBasis
  have hsq : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  split_ifs
  · rw [abs_mul, abs_of_nonneg hsq]; exact mul_le_of_le_one_right hsq (Real.abs_cos_le_one _)
  · rw [abs_mul, abs_of_nonneg hsq]; exact mul_le_of_le_one_right hsq (Real.abs_sin_le_one _)
  · exact (Real.abs_cos_le_one _).trans (Real.le_sqrt_of_sq_le (by norm_num))

theorem latPhase_negMod_add_sub {N : ℕ} (hN : 1 ≤ N) (k : ℤ × ℤ) (x y : Fin N × Fin N) :
    ∃ m : ℤ, (latPhase N (negMod N k) x - latPhase N (negMod N k) y) +
      (latPhase N k x - latPhase N k y) = (m : ℝ) * (2 * Real.pi) := by
  obtain ⟨q₁, hq₁⟩ := negMod1D_add_dvd N k.1
  obtain ⟨q₂, hq₂⟩ := negMod1D_add_dvd N k.2
  have hNne : (N : ℝ) ≠ 0 := by positivity
  refine ⟨q₁ * ((x.1.1 : ℤ) - (y.1.1 : ℤ)) + q₂ * ((x.2.1 : ℤ) - (y.2.1 : ℤ)), ?_⟩
  have hq₁R : ((negMod N k).1 : ℝ) + (k.1 : ℝ) = (N : ℝ) * (q₁ : ℝ) := by exact_mod_cast hq₁
  have hq₂R : ((negMod N k).2 : ℝ) + (k.2 : ℝ) = (N : ℝ) * (q₂ : ℝ) := by exact_mod_cast hq₂
  unfold latPhase; push_cast; field_simp [hNne]
  linear_combination ((x.1.1 : ℝ) - (y.1.1 : ℝ)) * hq₁R + ((x.2.1 : ℝ) - (y.2.1 : ℝ)) * hq₂R

private lemma cos_latPhase_negMod_sub {N : ℕ} (hN : 1 ≤ N) (k : ℤ × ℤ) (x y : Fin N × Fin N) :
    Real.cos (latPhase N (negMod N k) x - latPhase N (negMod N k) y) =
      Real.cos (latPhase N k x - latPhase N k y) := by
  obtain ⟨m, hm⟩ := latPhase_negMod_add_sub hN k x y
  rw [show latPhase N (negMod N k) x - latPhase N (negMod N k) y =
      -(latPhase N k x - latPhase N k y) + (m : ℝ) * (2 * Real.pi) by linarith,
    Real.cos_add_int_mul_two_pi, Real.cos_neg]

private lemma sin_latPhase_eq_zero_of_self_conj {N : ℕ} (hN : 1 ≤ N) {k : ℤ × ℤ}
    (hk : negMod N k = k) (x : Fin N × Fin N) : Real.sin (latPhase N k x) = 0 := by
  obtain ⟨q₁, hq₁⟩ := negMod1D_add_dvd N k.1
  obtain ⟨q₂, hq₂⟩ := negMod1D_add_dvd N k.2
  have hk1 : (negMod N k).1 = k.1 := congrArg Prod.fst hk
  have hk2 : (negMod N k).2 = k.2 := congrArg Prod.snd hk
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hphase : latPhase N k x = ((q₁ * (x.1.1 : ℤ) + q₂ * (x.2.1 : ℤ) : ℤ) : ℝ) * Real.pi := by
    have hq₁R : 2 * (k.1 : ℝ) = (N : ℝ) * (q₁ : ℝ) := by
      have : (2 : ℤ) * k.1 = (N : ℤ) * q₁ := by change (negMod N k).1 + k.1 = _ at hq₁; rw [hk1] at hq₁; omega
      exact_mod_cast this
    have hq₂R : 2 * (k.2 : ℝ) = (N : ℝ) * (q₂ : ℝ) := by
      have : (2 : ℤ) * k.2 = (N : ℤ) * q₂ := by change (negMod N k).2 + k.2 = _ at hq₂; rw [hk2] at hq₂; omega
      exact_mod_cast this
    unfold latPhase; push_cast; field_simp [hNne]
    linear_combination (x.1.1 : ℝ) * hq₁R + (x.2.1 : ℝ) * hq₂R
  rw [hphase, Real.sin_int_mul_pi]

/-- Exact opposite-mode pairing identity for `latBasis`. -/
theorem latBasis_pair_mul {N : ℕ} (hN : 1 ≤ N) {k : ℤ × ℤ} (hk : k ∈ latFreq2D N) (x y : Fin N × Fin N) :
    latBasis N k x * latBasis N k y +
      latBasis N (negMod N k) x * latBasis N (negMod N k) y =
      Real.cos (latPhase N k x - latPhase N k y) +
        Real.cos (latPhase N (negMod N k) x - latPhase N (negMod N k) y) := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
  have hnn : negMod N (negMod N k) = k := negMod_negMod hk
  rw [cos_latPhase_negMod_sub hN k x y]
  rcases isPosLatMode_trichotomy hk with ⟨hself, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [latBasis, hself, h1, ↓reduceIte]
    rw [Real.cos_sub, sin_latPhase_eq_zero_of_self_conj hN hself x,
      sin_latPhase_eq_zero_of_self_conj hN hself y]; ring
  · simp only [latBasis, h1, h2, hnn, ↓reduceIte]
    have hcs := Real.cos_sub (latPhase N k x) (latPhase N k y)
    linear_combination 2 * hcs.symm +
      (Real.cos (latPhase N k x) * Real.cos (latPhase N k y) +
        Real.sin (latPhase N k x) * Real.sin (latPhase N k y)) * hsq2
  · simp only [latBasis, h1, h2, ↓reduceIte]
    have hcs := Real.cos_sub (latPhase N (negMod N k) x) (latPhase N (negMod N k) y)
    rw [cos_latPhase_negMod_sub hN k x y] at hcs
    linear_combination 2 * hcs.symm +
      (Real.sin (latPhase N (negMod N k) x) * Real.sin (latPhase N (negMod N k) y) +
        Real.cos (latPhase N (negMod N k) x) * Real.cos (latPhase N (negMod N k) y)) * hsq2

theorem sum_latBasis_mul_eq_cos {N : ℕ} (hN : 1 ≤ N) {S : Finset (ℤ × ℤ)}
    (hSF : S ⊆ latFreq2D N) (hS : ∀ k ∈ S, negMod N k ∈ S)
    (w : ℤ × ℤ → ℝ) (hw : ∀ k, w (negMod N k) = w k) (x y : Fin N × Fin N) :
    ∑ k ∈ S, w k * (latBasis N k x * latBasis N k y) =
      ∑ k ∈ S, w k * Real.cos (latPhase N k x - latPhase N k y) := by
  have hneg : ∀ F : ℤ × ℤ → ℝ, ∑ k ∈ S, F (negMod N k) = ∑ k ∈ S, F k := fun F =>
    Finset.sum_nbij (negMod N) (fun _ hk => hS _ hk)
      (fun a ha b hb h => by
        have := congrArg (negMod N) h
        rwa [negMod_negMod (hSF ha), negMod_negMod (hSF hb)] at this)
      (fun k hk => ⟨negMod N k, hS _ hk, negMod_negMod (hSF hk)⟩) (fun _ _ => rfl)
  have h2 : 2 * ∑ k ∈ S, w k * (latBasis N k x * latBasis N k y) =
      2 * ∑ k ∈ S, w k * Real.cos (latPhase N k x - latPhase N k y) := by
    rw [two_mul, two_mul]
    conv_lhs => rhs; rw [← hneg]
    conv_rhs => rhs; rw [← hneg]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hw k, ← mul_add, ← mul_add, latBasis_pair_mul hN (hSF hk) x y]
  linarith

/-! ### 2. Lattice Torus Eigenvalues and Uniform-in-`δ` Spectral Dominance -/

/-- Lattice spacing `δ = L / N`. -/
def latSpacing (L : ℝ) (N : ℕ) : ℝ := L / (N : ℝ)

theorem latSpacing_pos {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) : 0 < latSpacing L N :=
  div_pos hL (Nat.cast_pos.mpr hN)

/-- Physical discrete torus massive-Laplacian eigenvalue
`ω_{δ,k}² = 4 δ⁻² (sin²(π k₁ / N) + sin²(π k₂ / N)) + m²`. -/
def latEig (L m : ℝ) (N : ℕ) (k : ℤ × ℤ) : ℝ :=
  4 * (latSpacing L N)⁻¹ ^ 2 *
    (Real.sin (Real.pi * (k.1 : ℝ) / (N : ℝ)) ^ 2 + Real.sin (Real.pi * (k.2 : ℝ) / (N : ℝ)) ^ 2) +
    m ^ 2

/-- Dimensionless torus mode eigenvalue `L² ω_{δ,k}² = 4 N² (sin²(π k₁/N) + sin²(π k₂/N)) + (L m)²`. -/
def latTorusEig (L m : ℝ) (N : ℕ) (k : ℤ × ℤ) : ℝ :=
  L ^ 2 * latEig L m N k

theorem latTorusEig_eq {L : ℝ} (hL : L ≠ 0) (m : ℝ) (N : ℕ) (k : ℤ × ℤ) :
    latTorusEig L m N k =
      4 * (N : ℝ) ^ 2 *
        (Real.sin (Real.pi * (k.1 : ℝ) / (N : ℝ)) ^ 2 + Real.sin (Real.pi * (k.2 : ℝ) / (N : ℝ)) ^ 2) +
        (L * m) ^ 2 := by
  unfold latTorusEig latEig latSpacing; field_simp [hL]

theorem latTorusEig_pos {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) (N : ℕ) (k : ℤ × ℤ) :
    0 < latTorusEig L m N k := by
  rw [latTorusEig_eq hL.ne']; positivity

theorem latTorusEig_negMod {L : ℝ} (hL : L ≠ 0) (m : ℝ) (N : ℕ) (k : ℤ × ℤ) :
    latTorusEig L m N (negMod N k) = latTorusEig L m N k := by
  have h1d : ∀ a : ℤ, Real.sin (Real.pi * (negMod1D N a : ℝ) / (N : ℝ)) ^ 2 =
      Real.sin (Real.pi * (a : ℝ) / (N : ℝ)) ^ 2 := fun a => by
    unfold negMod1D; split_ifs
    · rfl
    · rw [Int.cast_neg, mul_neg, neg_div, Real.sin_neg, neg_sq]
  rw [latTorusEig_eq hL, latTorusEig_eq hL, negMod, h1d k.1, h1d k.2]

private lemma sin_sq_ge_four_div_pi_sq {N : ℕ} (hN : 1 ≤ N) {a : ℤ} (ha : a ∈ latFreq1D N) :
    4 * (a : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ Real.sin (Real.pi * (a : ℝ) / (N : ℝ)) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set θ : ℝ := Real.pi * |(a : ℝ)| / (N : ℝ)
  have hθ0 : 0 ≤ θ := by positivity
  have hθle : θ ≤ Real.pi / 2 := by
    have ha' := abs_le_half_of_mem_latFreq1D ha
    dsimp only [θ]; rw [div_le_iff₀ hNpos]
    have h1 := mul_le_mul_of_nonneg_left ha' Real.pi_pos.le
    linarith
  have hsin := Real.mul_le_sin hθ0 hθle
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hsin_abs : |Real.sin (Real.pi * (a : ℝ) / (N : ℝ))| = Real.sin θ := by
    rcases le_total 0 (a : ℝ) with h | h
    · have heq : Real.pi * (a : ℝ) / (N : ℝ) = θ := by dsimp only [θ]; rw [abs_of_nonneg h]
      rw [heq, abs_of_nonneg hsin_nn]
    · have heq : Real.pi * (a : ℝ) / (N : ℝ) = -θ := by dsimp only [θ]; rw [abs_of_nonpos h]; ring
      rw [heq, Real.sin_neg, abs_neg, abs_of_nonneg hsin_nn]
  have hlin : 2 * |(a : ℝ)| / (N : ℝ) ≤ |Real.sin (Real.pi * (a : ℝ) / (N : ℝ))| := by
    rw [hsin_abs]
    have hsimp : 2 / Real.pi * θ = 2 * |(a : ℝ)| / (N : ℝ) := by
      dsimp only [θ]; field_simp [Real.pi_ne_zero]
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) hlin 2
  rw [sq_abs, div_pow, mul_pow, sq_abs] at hsq
  linarith

/-- **Uniform-in-`δ` spectral dominance over the continuum Laplacian:**
for every `N ≥ 1` and every `k ∈ latFreq2D N`,
`(4 / π²) * gffEig ((π / 2) * L * m) k ≤ latTorusEig L m N k`. -/
theorem latTorusEig_ge_continuum {L : ℝ} (hL : 0 < L) (m : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {k : ℤ × ℤ} (hk : k ∈ latFreq2D N) :
    (4 / Real.pi ^ 2) * gffEig ((Real.pi / 2) * L * m) k ≤ latTorusEig L m N k := by
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have h1 := sin_sq_ge_four_div_pi_sq hN (Finset.mem_product.mp hk).1
  have h2 := sin_sq_ge_four_div_pi_sq hN (Finset.mem_product.mp hk).2
  rw [latTorusEig_eq hL.ne']
  have hlhs : (4 / Real.pi ^ 2) * gffEig ((Real.pi / 2) * L * m) k =
      16 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) + (L * m) ^ 2 := by
    unfold gffEig; field_simp [Real.pi_ne_zero]; ring
  rw [hlhs]
  have hmul : 16 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) =
      4 * (N : ℝ) ^ 2 * (4 * (k.1 : ℝ) ^ 2 / (N : ℝ) ^ 2 + 4 * (k.2 : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
    field_simp [hNne]; ring
  rw [hmul]; nlinarith [sq_nonneg (N : ℝ)]

/-- **Uniform-in-`δ` `modeWeight` bound:**
`(latTorusEig L m N k)⁻¹ ≤ (min ((L * m)²) 16)⁻¹ * (modeWeight k)⁻¹` for all `k ∈ latFreq2D N`. -/
theorem latTorusEig_inv_le_modeWeight {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN : 1 ≤ N) {k : ℤ × ℤ} (hk : k ∈ latFreq2D N) :
    (latTorusEig L m N k)⁻¹ ≤ (min ((L * m) ^ 2) 16)⁻¹ * (modeWeight k)⁻¹ := by
  have hge := latTorusEig_ge_continuum hL m hN hk
  have hlhs : (4 / Real.pi ^ 2) * gffEig ((Real.pi / 2) * L * m) k =
      16 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) + (L * m) ^ 2 := by
    unfold gffEig; field_simp [Real.pi_ne_zero]; ring
  rw [hlhs] at hge
  have hc : 0 < min ((L * m) ^ 2) 16 := lt_min (by positivity) (by norm_num)
  have hmw : min ((L * m) ^ 2) 16 * modeWeight k ≤ latTorusEig L m N k := by
    unfold modeWeight
    have hm1 : min ((L * m) ^ 2) 16 ≤ (L * m) ^ 2 := min_le_left _ _
    have hm2 : min ((L * m) ^ 2) 16 ≤ 16 := min_le_right _ _
    nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
  rw [← mul_inv]
  exact inv_anti₀ (mul_pos hc (modeWeight_pos k)) hmw

/-! ### 3. Discrete Complex Exponentials, Parseval Identity, and Shifted Bessel Inequality -/

/-- Discrete complex exponential `χ_k(x) = exp(2π i (k₁ x₁ + k₂ x₂) / N)`. -/
def latExp (N : ℕ) (k : ℤ × ℤ) (x : Fin N × Fin N) : ℂ :=
  Complex.exp ((latPhase N k x : ℂ) * Complex.I)

theorem latExp_conj (N : ℕ) (k : ℤ × ℤ) (x : Fin N × Fin N) :
    starRingEnd ℂ (latExp N k x) = Complex.exp (-(latPhase N k x : ℂ) * Complex.I) := by
  unfold latExp; rw [← Complex.exp_conj]; simp

theorem latExp_mul_conj (N : ℕ) (k : ℤ × ℤ) (x y : Fin N × Fin N) :
    latExp N k x * starRingEnd ℂ (latExp N k y) =
      Complex.exp (((latPhase N k x - latPhase N k y : ℝ) : ℂ) * Complex.I) := by
  rw [latExp, latExp_conj, ← Complex.exp_add]; congr 1; push_cast; ring

theorem latExp_add (N : ℕ) (k l : ℤ × ℤ) (x : Fin N × Fin N) :
    latExp N (k + l) x = latExp N k x * latExp N l x := by
  unfold latExp latPhase; rw [← Complex.exp_add]; congr 1
  simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem latExp_zero (N : ℕ) (x : Fin N × Fin N) : latExp N (0, 0) x = 1 := by
  simp [latExp, latPhase]

/-- 1D discrete geometric sum `∑_{j : Fin N} exp(2π i a j / N) = N` if `N ∣ a`, else `0`. -/
theorem sum_latExp_1d {N : ℕ} (hN : 1 ≤ N) (a : ℤ) :
    ∑ j : Fin N, Complex.exp (((2 * Real.pi * ((a : ℝ) * (j.1 : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      if (N : ℤ) ∣ a then (N : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (((2 * Real.pi * (a : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)
  have hpow : ∀ j : ℕ, Complex.exp (((2 * Real.pi * ((a : ℝ) * (j : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) = ζ ^ j := fun j => by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hsum : ∑ j : Fin N, Complex.exp (((2 * Real.pi * ((a : ℝ) * (j.1 : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      ∑ j ∈ Finset.range N, ζ ^ j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => Complex.exp (((2 * Real.pi * ((a : ℝ) * (j : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) N]
    exact Finset.sum_congr rfl fun j _ => hpow j
  rw [hsum]
  have hNne : (N : ℝ) ≠ 0 := by positivity
  by_cases hd : (N : ℤ) ∣ a
  · rw [if_pos hd]
    obtain ⟨q, rfl⟩ := hd
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      have harg : (2 * Real.pi * (((N : ℤ) * q : ℤ) : ℝ) / (N : ℝ) : ℝ) = (q : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hNne]
      rw [harg]; push_cast
      simpa [mul_assoc, mul_comm, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I q
    simp [hζ1]
  · rw [if_neg hd]
    have hζN : ζ ^ N = 1 := by
      rw [← hpow N]
      have harg : (2 * Real.pi * ((a : ℝ) * (N : ℝ)) / (N : ℝ) : ℝ) = (a : ℝ) * (2 * Real.pi) := by
        field_simp [hNne]
      rw [harg]; push_cast
      simpa [mul_assoc, mul_comm, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I a
    have hζne1 : ζ ≠ 1 := by
      intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨q, hq⟩ := h1
      have hIm := congrArg Complex.im hq
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, zero_mul, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat] at hIm
      have h1 : 2 * Real.pi * (a : ℝ) / (N : ℝ) = (q : ℝ) * (2 * Real.pi) := by
        simpa [Complex.mul_re] using hIm
      have h2 : (a : ℝ) = (N : ℝ) * (q : ℝ) := by field_simp [hNne, Real.pi_ne_zero] at h1; linarith
      exact hd ⟨q, by exact_mod_cast h2⟩
    have hgeom : (∑ j ∈ Finset.range N, ζ ^ j) * (ζ - 1) = ζ ^ N - 1 := geom_sum_mul ζ N
    rw [hζN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζne1)

/-- 2D discrete Fourier orthogonality on `Fin N × Fin N`. -/
theorem sum_latExp_2d {N : ℕ} (hN : 1 ≤ N) (k : ℤ × ℤ) :
    ∑ x : Fin N × Fin N, latExp N k x =
      if (N : ℤ) ∣ k.1 ∧ (N : ℤ) ∣ k.2 then ((N : ℂ) ^ 2) else 0 := by
  rw [Fintype.sum_prod_type]
  have hfac : ∀ x₁ x₂ : Fin N, latExp N k (x₁, x₂) =
      Complex.exp (((2 * Real.pi * ((k.1 : ℝ) * (x₁.1 : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((2 * Real.pi * ((k.2 : ℝ) * (x₂.1 : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := fun x₁ x₂ => by
    unfold latExp latPhase; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, sum_latExp_1d hN]
  by_cases h1 : (N : ℤ) ∣ k.1 <;> by_cases h2 : (N : ℤ) ∣ k.2 <;> simp [h1, h2, sq]

/-- Dual 1D orthogonality over `latFreq1D N`. -/
theorem sum_latFreq1D_exp {N : ℕ} (hN : 1 ≤ N) (d : ℤ) :
    ∑ k ∈ latFreq1D N, Complex.exp (((2 * Real.pi * ((k : ℝ) * (d : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      if (N : ℤ) ∣ d then (N : ℂ) else 0 := by
  let a₀ : ℤ := -((N / 2 : ℕ) : ℤ)
  let e : Fin N → ℤ := fun j => a₀ + (j.1 : ℤ)
  have hbij : ∑ k ∈ latFreq1D N, Complex.exp (((2 * Real.pi * ((k : ℝ) * (d : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      ∑ j : Fin N, Complex.exp (((2 * Real.pi * ((e j : ℝ) * (d : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) :=
    (Finset.sum_nbij e (fun j _ => by simp only [latFreq1D, Finset.mem_Ico, e, a₀]; omega)
      (fun i _ j _ h => Fin.ext (by simp only [e] at h; omega))
      (fun k hk => by
        simp only [Finset.mem_coe, latFreq1D, Finset.mem_Ico] at hk
        refine ⟨⟨(k - a₀).toNat, by simp only [a₀]; omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        simp only [e, a₀]; omega)
      (fun _ _ => rfl)).symm
  rw [hbij]
  let c : ℂ := Complex.exp (((2 * Real.pi * ((a₀ : ℝ) * (d : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I)
  have hfac : ∀ j : Fin N, Complex.exp (((2 * Real.pi * ((e j : ℝ) * (d : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      c * Complex.exp (((2 * Real.pi * ((d : ℝ) * (j.1 : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := fun j => by
    dsimp only [c, e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hfac, ← Finset.mul_sum, sum_latExp_1d hN]
  by_cases hd : (N : ℤ) ∣ d
  · rw [if_pos hd]
    obtain ⟨q, rfl⟩ := hd
    have hc1 : c = 1 := by
      dsimp only [c]; have hNne : (N : ℝ) ≠ 0 := by positivity
      have harg : (2 * Real.pi * ((a₀ : ℝ) * (((N : ℤ) * q : ℤ) : ℝ)) / (N : ℝ) : ℝ) = ((a₀ * q : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hNne]
      rw [harg]; push_cast
      simpa [mul_assoc, mul_comm, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I (a₀ * q)
    rw [hc1, one_mul]
  · simp [hd]

/-- Dual 2D completeness relation over `latFreq2D N`. -/
theorem sum_latFreq2D_latExp_mul_conj {N : ℕ} (hN : 1 ≤ N) (x y : Fin N × Fin N) :
    ∑ k ∈ latFreq2D N, latExp N k x * starRingEnd ℂ (latExp N k y) =
      if x = y then ((N : ℂ) ^ 2) else 0 := by
  have hfac : ∀ k : ℤ × ℤ, latExp N k x * starRingEnd ℂ (latExp N k y) =
      Complex.exp (((2 * Real.pi * ((k.1 : ℝ) * (((x.1.1 : ℤ) - (y.1.1 : ℤ) : ℤ) : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((2 * Real.pi * ((k.2 : ℝ) * (((x.2.1 : ℤ) - (y.2.1 : ℤ) : ℤ) : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := fun k => by
    rw [latExp_mul_conj, ← Complex.exp_add]; unfold latPhase; congr 1; push_cast; ring
  unfold latFreq2D; rw [Finset.sum_product]
  simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, sum_latFreq1D_exp hN]
  have hdvd : ∀ a b : Fin N, (N : ℤ) ∣ ((a.1 : ℤ) - (b.1 : ℤ)) ↔ a = b := fun a b => by
    constructor
    · rintro ⟨q, hq⟩
      have hq0 : q = 0 := by
        have hlt : -((N : ℤ)) < (a.1 : ℤ) - (b.1 : ℤ) ∧ (a.1 : ℤ) - (b.1 : ℤ) < (N : ℤ) := by omega
        nlinarith
      subst hq0; exact Fin.ext (by omega)
    · rintro rfl; simp
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2
  · have hxy : x = y := Prod.ext h1 h2
    simp [hxy, sq]
  · have hxy : x ≠ y := fun h => h2 (congrArg Prod.snd h)
    simp [(hdvd x.2 y.2).not.mpr h2, hxy]
  · have hxy : x ≠ y := fun h => h1 (congrArg Prod.fst h)
    simp [(hdvd x.1 y.1).not.mpr h1, hxy]
  · have hxy : x ≠ y := fun h => h1 (congrArg Prod.fst h)
    simp [(hdvd x.1 y.1).not.mpr h1, hxy]

/-- Discrete complex Fourier coefficient `f̂_δ(k) = N⁻² ∑_{x ∈ (Fin N)²} f(x) χ_k(x)`. -/
def latFHat (N : ℕ) (f : Fin N × Fin N → ℝ) (k : ℤ × ℤ) : ℂ :=
  ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ x : Fin N × Fin N, (f x : ℂ) * latExp N k x

/-- Exact discrete Parseval identity on `T²_{L,δ}`:
`∑_{k ∈ latFreq2D N} ‖latFHat N f k‖² = N⁻² ∑_{x ∈ (Fin N)²} (f x)²`. -/
theorem sum_latFHat_norm_sq_eq {N : ℕ} (hN : 1 ≤ N) (f : Fin N × Fin N → ℝ) :
    ∑ k ∈ latFreq2D N, ‖latFHat N f k‖ ^ 2 = ((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x) ^ 2 := by
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hC : ((∑ k ∈ latFreq2D N, ‖latFHat N f k‖ ^ 2 : ℝ) : ℂ) =
      (((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x) ^ 2 : ℝ) := by
    push_cast
    have hnorm : ∀ k : ℤ × ℤ, (‖latFHat N f k‖ : ℂ) ^ 2 = latFHat N f k * starRingEnd ℂ (latFHat N f k) := fun k => by
      rw [mul_comm, Complex.conj_mul']
    simp_rw [hnorm, latFHat, map_mul, Complex.conj_ofReal, map_sum, map_mul, Complex.conj_ofReal]
    push_cast
    have hpull : ∀ k : ℤ × ℤ,
        (((N : ℂ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x : ℂ) * latExp N k x) *
          (((N : ℂ) ^ 2)⁻¹ * ∑ y : Fin N × Fin N, (f y : ℂ) * starRingEnd ℂ (latExp N k y)) =
        ((N : ℂ) ^ 2)⁻¹ * ((N : ℂ) ^ 2)⁻¹ *
          ∑ x : Fin N × Fin N, ∑ y : Fin N × Fin N,
            ((f x : ℂ) * (f y : ℂ)) * (latExp N k x * starRingEnd ℂ (latExp N k y)) := fun k => by
      have hre : ∀ a b d : ℂ, (a * b) * (a * d) = a * a * (b * d) := fun _ _ _ => by ring
      rw [hre]; congr 1; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hpull, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := latFreq2D N), ← Finset.mul_sum, sum_latFreq2D_latExp_mul_conj hN]
    have hdiag : ∑ x : Fin N × Fin N, ∑ y : Fin N × Fin N,
        ((f x : ℂ) * (f y : ℂ)) * (if x = y then (N : ℂ) ^ 2 else 0) =
        (N : ℂ) ^ 2 * ∑ x : Fin N × Fin N, (f x : ℂ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x (fun y _ hy => by rw [if_neg hy.symm, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [if_pos rfl]; ring
    rw [hdiag]; have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNne
    field_simp [hNC]
  exact Complex.ofReal_injective hC

/-- **Shifted discrete Bessel inequality on `T²_{L,δ}`:**
for every `S ⊆ latFreq2D N` and every momentum shift `h : ℤ × ℤ`,
`∑_{k ∈ S} ‖latFHat N f (k + h)‖² ≤ N⁻² ∑_{x ∈ (Fin N)²} (f x)²`. -/
theorem lat_bessel_shift {N : ℕ} (hN : 1 ≤ N) (f : Fin N × Fin N → ℝ)
    {S : Finset (ℤ × ℤ)} (hS : S ⊆ latFreq2D N) (h : ℤ × ℤ) :
    ∑ k ∈ S, ‖latFHat N f (k + h)‖ ^ 2 ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x) ^ 2 := by
  let red1D : ℤ → ℤ := fun a => ((a + ((N / 2 : ℕ) : ℤ)) % (N : ℤ)) - ((N / 2 : ℕ) : ℤ)
  have hred_mem : ∀ a : ℤ, red1D a ∈ latFreq1D N := fun a => by
    simp only [latFreq1D, Finset.mem_Ico, red1D]
    have hNpos : (0 : ℤ) < (N : ℤ) := by omega
    have h0 := Int.emod_nonneg (a + ((N / 2 : ℕ) : ℤ)) hNpos.ne'
    have h1 := Int.emod_lt_of_pos (a + ((N / 2 : ℕ) : ℤ)) hNpos
    omega
  have hred_dvd : ∀ a : ℤ, (N : ℤ) ∣ (a - red1D a) := fun a => by
    have hdiv := Int.emod_add_mul_ediv (a + ((N / 2 : ℕ) : ℤ)) (N : ℤ)
    refine ⟨(a + ((N / 2 : ℕ) : ℤ)) / (N : ℤ), ?_⟩
    dsimp only [red1D]; linarith
  let red : ℤ × ℤ → ℤ × ℤ := fun k => (red1D k.1, red1D k.2)
  have hfh_eq : ∀ k : ℤ × ℤ, latFHat N f (k + h) = latFHat N f (red (k + h)) := fun k => by
    unfold latFHat; congr 1; refine Finset.sum_congr rfl fun x _ => ?_; congr 1
    obtain ⟨q₁, hq₁⟩ := hred_dvd (k.1 + h.1); obtain ⟨q₂, hq₂⟩ := hred_dvd (k.2 + h.2)
    have hNne : (N : ℝ) ≠ 0 := by positivity
    unfold latExp latPhase
    have hR : 2 * Real.pi * (((k + h).1 : ℝ) * (x.1.1 : ℝ) + ((k + h).2 : ℝ) * (x.2.1 : ℝ)) / (N : ℝ) =
        2 * Real.pi * (((red (k + h)).1 : ℝ) * (x.1.1 : ℝ) + ((red (k + h)).2 : ℝ) * (x.2.1 : ℝ)) / (N : ℝ) +
        ((q₁ * (x.1.1 : ℤ) + q₂ * (x.2.1 : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      have h1R : ((k.1 + h.1 : ℤ) : ℝ) - (red1D (k.1 + h.1) : ℝ) = (N : ℝ) * (q₁ : ℝ) := by exact_mod_cast hq₁
      have h2R : ((k.2 + h.2 : ℤ) : ℝ) - (red1D (k.2 + h.2) : ℝ) = (N : ℝ) * (q₂ : ℝ) := by exact_mod_cast hq₂
      simp only [Prod.fst_add, Prod.snd_add, red]; push_cast at h1R h2R ⊢
      field_simp [hNne]
      linear_combination (x.1.1 : ℝ) * h1R + (x.2.1 : ℝ) * h2R
    rw [hR, Complex.ofReal_add, add_mul, Complex.exp_add]
    have h1 : ((((q₁ * (x.1.1 : ℤ) + q₂ * (x.2.1 : ℤ) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        ((q₁ * (x.1.1 : ℤ) + q₂ * (x.2.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hinj : Set.InjOn (fun k => red (k + h)) (S : Set (ℤ × ℤ)) := fun a ha b hb heq => by
    have haF := hS ha; have hbF := hS hb
    simp only [latFreq2D, latFreq1D, Finset.mem_product, Finset.mem_Ico] at haF hbF
    have h1 : red1D (a.1 + h.1) = red1D (b.1 + h.1) := congrArg Prod.fst heq
    have h2 : red1D (a.2 + h.2) = red1D (b.2 + h.2) := congrArg Prod.snd heq
    obtain ⟨q₁, hq₁⟩ := hred_dvd (a.1 + h.1); obtain ⟨p₁, hp₁⟩ := hred_dvd (b.1 + h.1)
    obtain ⟨q₂, hq₂⟩ := hred_dvd (a.2 + h.2); obtain ⟨p₂, hp₂⟩ := hred_dvd (b.2 + h.2)
    have hd1 : a.1 - b.1 = (N : ℤ) * (q₁ - p₁) := by linarith
    have hd2 : a.2 - b.2 = (N : ℤ) * (q₂ - p₂) := by linarith
    have hlt1 : -((N : ℤ)) < a.1 - b.1 ∧ a.1 - b.1 < (N : ℤ) := by omega
    have hlt2 : -((N : ℤ)) < a.2 - b.2 ∧ a.2 - b.2 < (N : ℤ) := by omega
    have hqp1 : q₁ - p₁ = 0 := by nlinarith
    have hqp2 : q₂ - p₂ = 0 := by nlinarith
    exact Prod.ext (by nlinarith) (by nlinarith)
  calc ∑ k ∈ S, ‖latFHat N f (k + h)‖ ^ 2
      = ∑ k ∈ S, ‖latFHat N f (red (k + h))‖ ^ 2 := Finset.sum_congr rfl fun k _ => by rw [hfh_eq k]
    _ = ∑ m ∈ S.image (fun k => red (k + h)), ‖latFHat N f m‖ ^ 2 :=
        (Finset.sum_image (f := fun m => ‖latFHat N f m‖ ^ 2) hinj).symm
    _ ≤ ∑ m ∈ latFreq2D N, ‖latFHat N f m‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
          exact Finset.mem_product.mpr ⟨hred_mem _, hred_mem _⟩) (fun _ _ _ => sq_nonneg _)
    _ = ((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x) ^ 2 := sum_latFHat_norm_sq_eq hN f

end

end SymmetryPhysics.QFT2D.Phi42D
