/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DTorusScaling

/-!
# Single-Unit-Square Neumann GFF Basis, Folding Map, and Mode Polynomials

Realizes the massive 2D Neumann Gaussian Free Field on `[0, 1]²` directly on the nonnegative
quadrant Fourier modes `2 * ω (n₁, n₂)` of `gffMeasure (2 * m)`:

1. **Neumann cosine basis and covariance (`cos1D`, `sin1D`, `cos2D`, `phiNeu`, `neuCov`, `neuVar`):**
   proves the exact Neumann eigenbasis covariance `neuCov_eq_cos2D`, symmetric-box cosine expansion
   `neuCov_eq_box_cos`, and uniform logarithmic variance bound `neuVar ≤ 4 * gffVar (2 * m) K`.
2. **Quartic+cubic lower bound and even folding (`wickPoly_four_cubic_ge`, `fold1D`, `gEven`):**
   proves the pointwise algebraic lower bound for `lam * W_4(v, t) - a * W_3(v, t)` and the
   measure-preserving folding identity `integral_unitSquare_gEven`.
3. **Mode-polynomial structure (`isModePoly_neuWick`, `memLp_neuWick`):**
   proves that every UV-cutoff smeared Neumann Wick power `neuWick m K d g` is a degree-`≤ d`
   mode polynomial in `natBox2D K` and lies in `L^p(gffMeasure (2 * m))` for all finite `p`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Neumann Cosine Basis, `phiNeu`, and Exact Covariance Identities -/

/-- Orthonormal 1D Neumann cosine basis `c_n(t)` on `[0, 1]`. -/
def cos1D (n : ℕ) (t : ℝ) : ℝ := if n = 0 then 1 else Real.sqrt 2 * Real.cos (Real.pi * (n : ℝ) * t)
/-- Orthonormal 1D Dirichlet sine basis `s_n(t)` on `[0, 1]` (zero at `n = 0`). -/
def sin1D (n : ℕ) (t : ℝ) : ℝ := if n = 0 then 0 else Real.sqrt 2 * Real.sin (Real.pi * (n : ℝ) * t)
/-- Orthonormal 2D Neumann cosine basis `c_{n₁}(x₁) c_{n₂}(x₂)` on `[0, 1]²`. -/
def cos2D (n : ℕ × ℕ) (x : ℝ × ℝ) : ℝ := cos1D n.1 x.1 * cos1D n.2 x.2
/-- Massive 2D Neumann Laplacian eigenvalue `π²(n₁² + n₂²) + m²`. -/
def neuEig (m : ℝ) (n : ℕ × ℕ) : ℝ := Real.pi ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) + m ^ 2
/-- Nonnegative quadrant mode box `[0, K]² ⊆ ℤ × ℤ`. -/
def natBox2D (K : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (0 : ℤ) (K : ℤ) ×ˢ Finset.Icc (0 : ℤ) (K : ℤ)

theorem neuEig_pos {m : ℝ} (hm : 0 < m) (n : ℕ × ℕ) : 0 < neuEig m n := by unfold neuEig; positivity
theorem continuous_cos1D (n : ℕ) : Continuous (cos1D n) := by unfold cos1D; split_ifs <;> fun_prop
theorem continuous_sin1D (n : ℕ) : Continuous (sin1D n) := by unfold sin1D; split_ifs <;> fun_prop
theorem continuous_cos2D (n : ℕ × ℕ) : Continuous (cos2D n) :=
  ((continuous_cos1D n.1).comp continuous_fst).mul ((continuous_cos1D n.2).comp continuous_snd)
theorem abs_cos1D_le (n : ℕ) (t : ℝ) : |cos1D n t| ≤ Real.sqrt 2 := by
  unfold cos1D; split_ifs
  · rw [abs_one]; exact Real.le_sqrt_of_sq_le (by norm_num)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)
theorem abs_cos2D_le (n : ℕ × ℕ) (x : ℝ × ℝ) : |cos2D n x| ≤ 2 := by
  unfold cos2D; rw [abs_mul]
  exact (mul_le_mul (abs_cos1D_le n.1 x.1) (abs_cos1D_le n.2 x.2) (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq
    (Real.mul_self_sqrt (by norm_num))
theorem natBox2D_mono {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) : natBox2D K₁ ⊆ natBox2D K₂ := fun _ hk => by
  simp only [natBox2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢; omega

/-- UV-cutoff Neumann GFF field on `[0, 1]²` realized directly on `gffMeasure (2 * m)`. -/
def phiNeu (K : ℕ) (ω : GFFSample) (x : ℝ × ℝ) : ℝ :=
  linMode (natBox2D K) (fun k => 2 * cos2D (k.1.toNat, k.2.toNat) x) ω

/-- Exact UV-cutoff Neumann 2-point covariance on `[0, 1]²`. -/
def neuCov (m : ℝ) (K : ℕ) (x y : ℝ × ℝ) : ℝ :=
  ∑ k ∈ natBox2D K, (2 * cos2D (k.1.toNat, k.2.toNat) x) * (2 * cos2D (k.1.toNat, k.2.toNat) y) *
    (gffEig (2 * m) k)⁻¹

/-- Pointwise UV-cutoff Neumann variance `neuVar m K x = neuCov m K x x`. -/
def neuVar (m : ℝ) (K : ℕ) (x : ℝ × ℝ) : ℝ := neuCov m K x x

/-- Exact Neumann eigenbasis formula for `neuCov m K x y`. -/
theorem neuCov_eq_cos2D (m : ℝ) (K : ℕ) (x y : ℝ × ℝ) :
    neuCov m K x y = ∑ n : Fin (K + 1) × Fin (K + 1),
      (neuEig m (n.1.1, n.2.1))⁻¹ * (cos2D (n.1.1, n.2.1) x * cos2D (n.1.1, n.2.1) y) := by
  unfold neuCov
  refine (Finset.sum_nbij (fun n : Fin (K + 1) × Fin (K + 1) => ((n.1.1 : ℤ), (n.2.1 : ℤ)))
    (fun n _ => by simp [natBox2D]; omega)
    (fun a _ b _ h => by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (Fin.ext (Int.ofNat.inj h1)) (Fin.ext (Int.ofNat.inj h2)))
    (fun k hk => by
      simp only [Finset.mem_coe, natBox2D, Finset.mem_product, Finset.mem_Icc] at hk
      refine ⟨(⟨k.1.toNat, by omega⟩, ⟨k.2.toNat, by omega⟩), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      ext <;> simp [Int.toNat_of_nonneg hk.1.1, Int.toNat_of_nonneg hk.2.1])
    fun n _ => ?_).symm
  have he : gffEig (2 * m) ((n.1.1 : ℤ), (n.2.1 : ℤ)) = 4 * neuEig m (n.1.1, n.2.1) := by
    unfold gffEig neuEig; push_cast; ring
  simp only [Int.toNat_natCast, he, mul_inv]; ring

/-- Equivalent symmetric-box cosine expansion of `neuCov m K x y`. -/
theorem neuCov_eq_box_cos (m : ℝ) (K : ℕ) (x y : ℝ × ℝ) :
    neuCov m K x y = ∑ k ∈ box2D K, 4 * (gffEig (2 * m) k)⁻¹ *
      (Real.cos (Real.pi * (k.1 : ℝ) * x.1) * Real.cos (Real.pi * (k.2 : ℝ) * x.2)) *
      (Real.cos (Real.pi * (k.1 : ℝ) * y.1) * Real.cos (Real.pi * (k.2 : ℝ) * y.2)) := by
  have h1d : ∀ (F : ℤ → ℝ), (∀ k, F (-k) = F k) →
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), F k =
        ∑ n : Fin (K + 1), (if n.1 = 0 then (1 : ℝ) else 2) * F (n.1 : ℤ) := fun F hF => by
    induction K with
    | zero => simp
    | succ r ih =>
      have hsplit : Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ) =
          insert (-((r + 1 : ℕ) : ℤ)) (insert ((r + 1 : ℕ) : ℤ) (Finset.Icc (-(r : ℤ)) (r : ℤ))) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), hF, ih,
        Fin.sum_univ_castSucc (n := r + 1)]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.succ_ne_zero, ↓reduceIte]; ring
  rw [neuCov_eq_cos2D]; unfold box2D; rw [Finset.sum_product]
  rw [h1d (fun k₁ => ∑ k₂ ∈ Finset.Icc (-(K : ℤ)) K, _) fun k₁ => Finset.sum_congr rfl fun k₂ _ => by
    have he : gffEig (2 * m) (-k₁, k₂) = gffEig (2 * m) (k₁, k₂) := by unfold gffEig; simp
    rw [he, Int.cast_neg, show Real.pi * -(k₁ : ℝ) * x.1 = -(Real.pi * (k₁ : ℝ) * x.1) by ring,
      show Real.pi * -(k₁ : ℝ) * y.1 = -(Real.pi * (k₁ : ℝ) * y.1) by ring, Real.cos_neg, Real.cos_neg]]
  have hinner : ∀ n₁ : Fin (K + 1),
      ∑ k₂ ∈ Finset.Icc (-(K : ℤ)) K, 4 * (gffEig (2 * m) ((n₁.1 : ℤ), k₂))⁻¹ *
          (Real.cos (Real.pi * ((n₁.1 : ℤ) : ℝ) * x.1) * Real.cos (Real.pi * (k₂ : ℝ) * x.2)) *
          (Real.cos (Real.pi * ((n₁.1 : ℤ) : ℝ) * y.1) * Real.cos (Real.pi * (k₂ : ℝ) * y.2)) =
      ∑ n₂ : Fin (K + 1), (if n₂.1 = 0 then (1 : ℝ) else 2) *
        (4 * (gffEig (2 * m) ((n₁.1 : ℤ), (n₂.1 : ℤ)))⁻¹ *
          (Real.cos (Real.pi * ((n₁.1 : ℤ) : ℝ) * x.1) * Real.cos (Real.pi * ((n₂.1 : ℤ) : ℝ) * x.2)) *
          (Real.cos (Real.pi * ((n₁.1 : ℤ) : ℝ) * y.1) * Real.cos (Real.pi * ((n₂.1 : ℤ) : ℝ) * y.2))) := fun n₁ =>
    h1d _ fun k₂ => by
      have he : gffEig (2 * m) ((n₁.1 : ℤ), -k₂) = gffEig (2 * m) ((n₁.1 : ℤ), k₂) := by unfold gffEig; simp
      rw [he, Int.cast_neg, show Real.pi * -(k₂ : ℝ) * x.2 = -(Real.pi * (k₂ : ℝ) * x.2) by ring,
        show Real.pi * -(k₂ : ℝ) * y.2 = -(Real.pi * (k₂ : ℝ) * y.2) by ring, Real.cos_neg, Real.cos_neg]
  simp_rw [hinner, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
  have heig : gffEig (2 * m) ((n₁.1 : ℤ), (n₂.1 : ℤ)) = 4 * neuEig m (n₁.1, n₂.1) := by
    unfold gffEig neuEig; push_cast; ring
  have hc : ∀ (n : ℕ) (a b : ℝ), cos1D n a * cos1D n b =
      (if n = 0 then (1 : ℝ) else 2) * (Real.cos (Real.pi * (n : ℝ) * a) * Real.cos (Real.pi * (n : ℝ) * b)) := fun n a b => by
    unfold cos1D; split_ifs with h
    · simp [h]
    · have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linear_combination Real.cos (Real.pi * (n : ℝ) * a) * Real.cos (Real.pi * (n : ℝ) * b) * hs
  rw [heig, mul_inv, cos2D, cos2D]; dsimp only
  rw [show cos1D n₁.1 x.1 * cos1D n₂.1 x.2 * (cos1D n₁.1 y.1 * cos1D n₂.1 y.2) =
      (cos1D n₁.1 x.1 * cos1D n₁.1 y.1) * (cos1D n₂.1 x.2 * cos1D n₂.1 y.2) by ring,
    hc n₁.1 x.1 y.1, hc n₂.1 x.2 y.2]; push_cast; ring

theorem neuVar_nonneg {m : ℝ} (hm : 0 < m) (K : ℕ) (x : ℝ × ℝ) : 0 ≤ neuVar m K x := by
  unfold neuVar neuCov
  exact Finset.sum_nonneg fun k _ => mul_nonneg (mul_self_nonneg _) (inv_nonneg.mpr (gffEig_pos (by positivity) k).le)

theorem neuVar_le_four_gffVar (m : ℝ) (hm : 0 < m) (K : ℕ) (x : ℝ × ℝ) :
    neuVar m K x ≤ 4 * gffVar (2 * m) K := by
  rw [neuVar, neuCov_eq_box_cos, gffVar, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have he : 0 ≤ (gffEig (2 * m) k)⁻¹ := inv_nonneg.mpr (gffEig_pos (by positivity) k).le
  have h1 : Real.cos (Real.pi * (k.1 : ℝ) * x.1) ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 : Real.cos (Real.pi * (k.2 : ℝ) * x.2) ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  have hprod : (Real.cos (Real.pi * (k.1 : ℝ) * x.1) * Real.cos (Real.pi * (k.2 : ℝ) * x.2)) ^ 2 ≤ 1 := by
    rw [mul_pow]; nlinarith [sq_nonneg (Real.cos (Real.pi * (k.1 : ℝ) * x.1)), sq_nonneg (Real.cos (Real.pi * (k.2 : ℝ) * x.2))]
  nlinarith [sq (Real.cos (Real.pi * (k.1 : ℝ) * x.1) * Real.cos (Real.pi * (k.2 : ℝ) * x.2))]

/-- Smeared UV-cutoff Neumann Wick power `∫_{[0,1]²} :φ_{Neu, K}^d(x): g(x) dx`. -/
def neuWick (m : ℝ) (K d : ℕ) (g : ℝ × ℝ → ℝ) (ω : GFFSample) : ℝ :=
  ∫ x in unitSquare, wickPoly d (neuVar m K x) (phiNeu K ω x) * g x

/-! ### 2. Pointwise Quartic+Cubic Lower Bound and Even Folding -/

/-- Pointwise algebraic lower bound for `lam * W_4(v, t) - a * W_3(v, t)` (`lam > 0, |a| ≤ B, v ≥ 0`). -/
theorem wickPoly_four_cubic_ge {lam B v : ℝ} (hlam : 0 < lam) (hB : 0 ≤ B) (hv : 0 ≤ v)
    {a : ℝ} (ha : |a| ≤ B) (t : ℝ) :
    -((33 * lam + 9 / 2 * B ^ 2) * v ^ 2 + (27 * B ^ 4 / (32 * lam ^ 3) + 1 / (4 * lam))) ≤
      lam * wickPoly 4 v t - a * wickPoly 3 v t := by
  rw [wickPoly_four, wickPoly_three]
  have h1 : |a * t ^ 3| ≤ lam / 2 * t ^ 4 + 27 * B ^ 4 / (32 * lam ^ 3) := by
    have hyoung : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 4 * x ^ 3 * y ≤ 3 * x ^ 4 + y ^ 4 := fun x y hx hy => by
      nlinarith [sq_nonneg (x - y), sq_nonneg (x + y), mul_nonneg (sq_nonneg (x - y)) (sq_nonneg x),
        mul_nonneg (sq_nonneg (x - y)) (mul_nonneg hx hy)]
    have hmul := hyoung (2 * lam * |t|) (3 * B) (by positivity) (by positivity)
    have h4t : |t| ^ 4 = t ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hpos : 0 < 32 * lam ^ 3 := by positivity
    have hsimpl : 32 * lam ^ 3 * (lam / 2 * t ^ 4 + 27 * B ^ 4 / (32 * lam ^ 3)) =
        16 * lam ^ 4 * |t| ^ 4 + 27 * B ^ 4 := by rw [h4t]; field_simp [hlam.ne']; ring
    have hcub : B * |t| ^ 3 ≤ lam / 2 * t ^ 4 + 27 * B ^ 4 / (32 * lam ^ 3) := by nlinarith
    rw [abs_mul, abs_pow]; exact (mul_le_mul_of_nonneg_right ha (pow_nonneg (abs_nonneg t) 3)).trans hcub
  have h2 : |3 * a * v * t| ≤ lam / 4 * t ^ 4 + 1 / (4 * lam) + 9 / 2 * B ^ 2 * v ^ 2 := by
    have habs : |3 * a * v * t| ≤ 3 * B * v * |t| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg hv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) hv) (abs_nonneg t)
    have h1a : |3 * a * v * t| ≤ 1 / 2 * t ^ 2 + 9 / 2 * B ^ 2 * v ^ 2 := by nlinarith [sq_nonneg (|t| - 3 * B * v), sq_abs t]
    have h2a : 1 / 2 * t ^ 2 ≤ lam / 4 * t ^ 4 + 1 / (4 * lam) := by
      have hsq : 0 ≤ (lam * t ^ 2 - 1) ^ 2 := sq_nonneg _
      have hsimpl : 4 * lam * (lam / 4 * t ^ 4 + 1 / (4 * lam)) = lam ^ 2 * t ^ 4 + 1 := by field_simp [hlam.ne']
      nlinarith
    linarith
  have h3 : -(36 * lam * v ^ 2) ≤ lam / 4 * t ^ 4 - 6 * lam * v * t ^ 2 := by nlinarith [sq_nonneg (t ^ 2 - 12 * v)]
  linarith [le_abs_self (a * t ^ 3), neg_le_abs (a * t ^ 3), le_abs_self (3 * a * v * t), neg_le_abs (3 * a * v * t)]

/-- Folding map `fold1D : [0, 1] → [0, 1]` symmetric under `u ↦ 1 - u`. -/
def fold1D (u : ℝ) : ℝ := if u ≤ 1 / 2 then 2 * u else 2 * (1 - u)
/-- Even 2-periodic extension `gEven g (u₁, u₂) = g (fold1D u₁, fold1D u₂)` on `[0, 1]²`. -/
def gEven (g : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : ℝ := g (fold1D u.1, fold1D u.2)
theorem measurable_fold1D : Measurable fold1D :=
  (measurable_const.mul measurable_id).ite measurableSet_Iic (measurable_const.mul (measurable_const.sub measurable_id))
theorem fold1D_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : fold1D u ∈ Set.Icc (0 : ℝ) 1 := by
  unfold fold1D; split_ifs with h <;> constructor <;> linarith [hu.1, hu.2]

theorem cos_pi_mul_fold1D (k : ℤ) (u : ℝ) :
    Real.cos (Real.pi * (k : ℝ) * fold1D u) = Real.cos (2 * Real.pi * (k : ℝ) * u) := by
  unfold fold1D; split_ifs
  · congr 1; ring
  · rw [show Real.pi * (k : ℝ) * (2 * (1 - u)) = -(2 * Real.pi * (k : ℝ) * u) + (k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg]

theorem integral_fold1D_eq {h : ℝ → ℝ} (hh : Measurable h) {M : ℝ} (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ M) :
    ∫ u in (0 : ℝ)..1, h (fold1D u) = ∫ t in (0 : ℝ)..1, h t := by
  have hhi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable (fun u => h (fold1D u)) volume a b := fun a b ha hab hb => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine (integrableOn_const (C := M) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      (hh.comp measurable_fold1D).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simpa [Real.norm_eq_abs] using hbd _ (fold1D_mem_Icc ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have h1 : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), h (fold1D u) = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, h t := by
    have hc : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), h (fold1D u) = ∫ u in (0 : ℝ)..(1 / 2 : ℝ), h (2 * u) :=
      intervalIntegral.integral_congr fun u hu => by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu; dsimp only [fold1D]; rw [if_pos hu.2]
    rw [hc, intervalIntegral.integral_comp_mul_left h (by norm_num : (2 : ℝ) ≠ 0)]; simp [smul_eq_mul, one_div]
  have h2 : ∫ u in (1 / 2 : ℝ)..1, h (fold1D u) = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, h t := by
    have hc : ∫ u in (1 / 2 : ℝ)..1, h (fold1D u) = ∫ u in (1 / 2 : ℝ)..1, h (-2 * u + 2) := by
      rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu => by
        simp only [fold1D, if_neg (by linarith [hu.1] : ¬ u ≤ 1 / 2)]; congr 1; ring
    rw [hc, intervalIntegral.integral_comp_mul_add h (by norm_num : (-2 : ℝ) ≠ 0) 2,
      show (-2 : ℝ) * (1 / 2) + 2 = 1 by norm_num, show (-2 : ℝ) * 1 + 2 = 0 by norm_num,
      intervalIntegral.integral_symm]; simp [smul_eq_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hhi 0 (1 / 2) le_rfl (by norm_num) (by norm_num))
    (hhi (1 / 2) 1 (by norm_num) (by norm_num) le_rfl), h1, h2]; ring

theorem integral_unitSquare_gEven {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) {M : ℝ}
    (hg_bd : ∀ x ∈ unitSquare, |g x| ≤ M) :
    ∫ u in unitSquare, gEven g u = ∫ x in unitSquare, g x := by
  have hint1 : IntegrableOn (gEven g) unitSquare volume :=
    (integrableOn_const (C := M) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      (hg_meas.comp ((measurable_fold1D.comp measurable_fst).prodMk (measurable_fold1D.comp measurable_snd))).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_unitSquare).mono fun u hu => by
        simpa [Real.norm_eq_abs, gEven] using hg_bd _ ⟨fold1D_mem_Icc hu.1, fold1D_mem_Icc hu.2⟩)
  have hint2 : IntegrableOn g unitSquare volume :=
    (integrableOn_const (C := M) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono' hg_meas.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by simpa [Real.norm_eq_abs] using hg_bd x hx)
  rw [integral_unitSquare_eq hint1, integral_unitSquare_eq hint2]
  have hin : ∀ u₁ ∈ Set.Icc (0 : ℝ) 1,
      ∫ u₂ in (0 : ℝ)..1, gEven g (u₁, u₂) = ∫ x₂ in (0 : ℝ)..1, g (fold1D u₁, x₂) := fun u₁ hu₁ =>
    integral_fold1D_eq (hg_meas.comp (measurable_const.prodMk measurable_id)) fun t ht =>
      hg_bd (fold1D u₁, t) ⟨fold1D_mem_Icc hu₁, ht⟩
  trans (∫ u₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, g (fold1D u₁, x₂))
  · exact intervalIntegral.integral_congr fun u₁ hu₁ => by
      rw [Set.uIcc_of_le zero_le_one] at hu₁; exact hin u₁ hu₁
  · have hm_out : Measurable (fun x₁ : ℝ => ∫ x₂ in (0 : ℝ)..1, g (x₁, x₂)) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      exact (hg_meas.stronglyMeasurable.integral_prod_right').measurable
    refine integral_fold1D_eq hm_out (M := M) fun t ht => ?_
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := M)
      (f := fun x₂ => g (t, x₂)) fun x₂ hx₂ => by
        rw [Set.uIoc_of_le zero_le_one] at hx₂
        simpa [Real.norm_eq_abs] using hg_bd (t, x₂) ⟨ht, ⟨hx₂.1.le, hx₂.2⟩⟩
    simpa [Real.norm_eq_abs] using hle

/-! ### 3. Mode-Polynomial Structure and `L^p` Integrability of `neuWick` -/

theorem continuous_neuVar (m : ℝ) (K : ℕ) : Continuous (neuVar m K) :=
  continuous_finsetSum _ fun _ _ =>
    (((continuous_const.mul (continuous_cos2D _)).mul (continuous_const.mul (continuous_cos2D _))).mul continuous_const)

theorem isModePoly_linear_comb {S : Finset (ℤ × ℤ)} {d : ℕ} {F G : GFFSample → ℝ}
    (a b : ℝ) (hF : IsModePoly S d F) (hG : IsModePoly S d G) :
    IsModePoly S d (fun ω => a * F ω + b * G ω) := by
  classical
  obtain ⟨I₁, c₁, hd₁, he₁⟩ := hF; obtain ⟨I₂, c₂, hd₂, he₂⟩ := hG
  refine ⟨I₁ ∪ I₂, fun α => (if α ∈ I₁ then a * c₁ α else 0) + (if α ∈ I₂ then b * c₂ α else 0),
    fun α hα => (Finset.mem_union.mp hα).elim (hd₁ α) (hd₂ α), fun ω => ?_⟩
  dsimp only; rw [he₁ ω, he₂ ω, Finset.mul_sum, Finset.mul_sum]
  have h1 : ∑ α ∈ I₁ ∪ I₂, (if α ∈ I₁ then a * c₁ α else 0) * ∏ k : S, (ω k.1) ^ (α k) =
      ∑ α ∈ I₁, a * (c₁ α * ∏ k : S, (ω k.1) ^ (α k)) := by
    rw [← Finset.sum_subset Finset.subset_union_left (fun _ _ h => by simp [h])]
    exact Finset.sum_congr rfl fun _ h => by simp [h]; ring
  have h2 : ∑ α ∈ I₁ ∪ I₂, (if α ∈ I₂ then b * c₂ α else 0) * ∏ k : S, (ω k.1) ^ (α k) =
      ∑ α ∈ I₂, b * (c₂ α * ∏ k : S, (ω k.1) ^ (α k)) := by
    rw [← Finset.sum_subset Finset.subset_union_right (fun _ _ h => by simp [h])]
    exact Finset.sum_congr rfl fun _ h => by simp [h]; ring
  rw [← h1, ← h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem isModePoly_mono_set {S₁ S₂ : Finset (ℤ × ℤ)} (hS : S₁ ⊆ S₂) {d : ℕ} {F : GFFSample → ℝ}
    (hF : IsModePoly S₁ d F) : IsModePoly S₂ d F := by
  classical
  obtain ⟨I, c, hd, he⟩ := hF
  let ext : (S₁ → ℕ) → (S₂ → ℕ) := fun α k => if hk : k.1 ∈ S₁ then α ⟨k.1, hk⟩ else 0
  have hext_inj : Function.Injective ext := fun _ _ h => funext fun k => by
    simpa [ext, k.2] using congrFun h ⟨k.1, hS k.2⟩
  have hext_deg : ∀ α, ∑ k : S₂, ext α k = ∑ k : S₁, α k := fun α => by
    rw [← Finset.sum_subset (Finset.filter_subset (fun k : S₂ => k.1 ∈ S₁) Finset.univ) fun k _ hk => by
      have hk' : k.1 ∉ S₁ := by simpa using hk
      dsimp only [ext]; rw [dif_neg hk']]
    exact (Finset.sum_nbij (fun k : S₁ => (⟨k.1, hS k.2⟩ : S₂)) (fun k _ => by simp [k.2])
      (fun a _ b _ h => Subtype.ext (congrArg (Subtype.val : S₂ → ℤ × ℤ) h))
      (fun k hk => by
        have hk' : k.1 ∈ S₁ := by simpa using hk
        exact ⟨⟨k.1, hk'⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
      fun k _ => by dsimp only [ext]; rw [dif_pos k.2]).symm
  have hext_prod : ∀ α (ω : GFFSample), ∏ k : S₂, (ω k.1) ^ (ext α k) = ∏ k : S₁, (ω k.1) ^ (α k) := fun α ω => by
    rw [← Finset.prod_subset (Finset.filter_subset (fun k : S₂ => k.1 ∈ S₁) Finset.univ) fun k _ hk => by
      have hk' : k.1 ∉ S₁ := by simpa using hk
      dsimp only [ext]; rw [dif_neg hk', pow_zero]]
    exact (Finset.prod_nbij (fun k : S₁ => (⟨k.1, hS k.2⟩ : S₂)) (fun k _ => by simp [k.2])
      (fun a _ b _ h => Subtype.ext (congrArg (Subtype.val : S₂ → ℤ × ℤ) h))
      (fun k hk => by
        have hk' : k.1 ∈ S₁ := by simpa using hk
        exact ⟨⟨k.1, hk'⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
      fun k _ => by dsimp only [ext]; rw [dif_pos k.2]).symm
  refine ⟨I.image ext, fun β => if h : ∃ α ∈ I, ext α = β then c (Classical.choose h) else 0, fun β hβ => ?_, fun ω => ?_⟩
  · obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ; rw [hext_deg]; exact hd α hα
  · rw [he ω, Finset.sum_image (fun _ _ _ _ h => hext_inj h)]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hex : ∃ α' ∈ I, ext α' = ext α := ⟨α, hα, rfl⟩
    simp only [hex, ↓reduceDIte, hext_inj (Classical.choose_spec hex).2, hext_prod]

/-- Every UV-cutoff smeared Neumann Wick power `neuWick m K d g` is a degree-`≤ d`
mode polynomial in `natBox2D K`. -/
theorem isModePoly_neuWick (m : ℝ) (K d : ℕ) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bd : ∀ x ∈ unitSquare, |g x| ≤ 1) : IsModePoly (natBox2D K) d (neuWick m K d g) := by
  classical
  let POn (r : ℕ) (G : GFFSample → ℝ × ℝ → ℝ) : Prop :=
    ∃ (I : Finset (natBox2D K → ℕ)) (c : (natBox2D K → ℕ) → ℝ × ℝ → ℝ),
      (∀ α ∈ I, ∑ k : natBox2D K, α k ≤ r) ∧ (∀ α ∈ I, Continuous (c α)) ∧
      ∀ ω x, G ω x = ∑ α ∈ I, c α x * ∏ k : natBox2D K, (ω k.1) ^ (α k)
  have hconst : ∀ r (h : ℝ × ℝ → ℝ), Continuous h → POn r (fun _ x => h x) := fun r h hh =>
    ⟨{0}, fun _ => h, fun α hα => by rw [Finset.mem_singleton.mp hα]; simp, fun _ _ => hh, fun _ _ => by simp⟩
  have hadd : ∀ {r G₁ G₂}, POn r G₁ → POn r G₂ → POn r (fun ω x => G₁ ω x + G₂ ω x) := by
    intro r G₁ G₂ ⟨I₁, c₁, hd₁, hc₁, he₁⟩ ⟨I₂, c₂, hd₂, hc₂, he₂⟩
    refine ⟨I₁ ∪ I₂, fun α x => (if α ∈ I₁ then c₁ α x else 0) + (if α ∈ I₂ then c₂ α x else 0),
      fun α hα => (Finset.mem_union.mp hα).elim (hd₁ α) (hd₂ α), fun α _ => ?_, fun ω x => ?_⟩
    · have h1 : Continuous fun x => if α ∈ I₁ then c₁ α x else 0 := by by_cases h : α ∈ I₁ <;> simp [h, hc₁, continuous_const]
      have h2 : Continuous fun x => if α ∈ I₂ then c₂ α x else 0 := by by_cases h : α ∈ I₂ <;> simp [h, hc₂, continuous_const]
      exact h1.add h2
    · dsimp only; rw [he₁, he₂]
      have h1 : ∑ α ∈ I₁ ∪ I₂, (if α ∈ I₁ then c₁ α x else 0) * ∏ k : natBox2D K, (ω k.1) ^ (α k) =
          ∑ α ∈ I₁, c₁ α x * ∏ k : natBox2D K, (ω k.1) ^ (α k) := by
        rw [← Finset.sum_subset Finset.subset_union_left fun _ _ h => by simp [h]]
        exact Finset.sum_congr rfl fun _ h => by simp [h]
      have h2 : ∑ α ∈ I₁ ∪ I₂, (if α ∈ I₂ then c₂ α x else 0) * ∏ k : natBox2D K, (ω k.1) ^ (α k) =
          ∑ α ∈ I₂, c₂ α x * ∏ k : natBox2D K, (ω k.1) ^ (α k) := by
        rw [← Finset.sum_subset Finset.subset_union_right fun _ _ h => by simp [h]]
        exact Finset.sum_congr rfl fun _ h => by simp [h]
      rw [← h1, ← h2, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hmul : ∀ {r₁ r₂ G₁ G₂}, POn r₁ G₁ → POn r₂ G₂ → POn (r₁ + r₂) (fun ω x => G₁ ω x * G₂ ω x) := by
    intro r₁ r₂ G₁ G₂ ⟨I₁, c₁, hd₁, hc₁, he₁⟩ ⟨I₂, c₂, hd₂, hc₂, he₂⟩
    have hsum : ∀ (s : Finset (natBox2D K → ℕ)) (f : (natBox2D K → ℕ) → GFFSample → ℝ × ℝ → ℝ),
        (∀ α ∈ s, POn (r₁ + r₂) (f α)) → POn (r₁ + r₂) (fun ω x => ∑ α ∈ s, f α ω x) := fun s f hf => by
      induction s using Finset.induction_on with
      | empty => simpa using hconst (r₁ + r₂) (fun _ => 0) continuous_const
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact hadd (hf a (Finset.mem_insert_self a s)) (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
    rw [show (fun ω x => G₁ ω x * G₂ ω x) = fun ω x => ∑ α₁ ∈ I₁, ∑ α₂ ∈ I₂,
        (c₁ α₁ x * c₂ α₂ x) * ∏ k : natBox2D K, (ω k.1) ^ (α₁ k + α₂ k) from funext fun ω => funext fun x => by
      rw [he₁, he₂, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp_rw [pow_add, Finset.prod_mul_distrib]; ring]
    refine hsum I₁ _ fun α₁ hα₁ => hsum I₂ _ fun α₂ hα₂ => ⟨{α₁ + α₂}, fun _ x => c₁ α₁ x * c₂ α₂ x, fun α hα => ?_,
      fun _ _ => (hc₁ α₁ hα₁).mul (hc₂ α₂ hα₂), fun _ _ => by simp⟩
    rw [Finset.mem_singleton.mp hα]; simp only [Pi.add_apply, Finset.sum_add_distrib]; exact add_le_add (hd₁ α₁ hα₁) (hd₂ α₂ hα₂)
  have hphi : POn 1 (phiNeu K) := by
    have hterm : ∀ k : natBox2D K, POn 1 (fun ω x => 2 * cos2D (k.1.1.toNat, k.1.2.toNat) x * ω k.1) := fun k =>
      ⟨{fun j => if j = k then 1 else 0}, fun _ x => 2 * cos2D (k.1.1.toNat, k.1.2.toNat) x,
        fun α hα => by rw [Finset.mem_singleton.mp hα]; simp, fun _ _ => continuous_const.mul (continuous_cos2D _),
        fun ω x => by simp only [Finset.sum_singleton]; rw [Finset.prod_eq_single k (fun j _ hj => by simp [hj]) (by simp)]; simp⟩
    rw [show phiNeu K = fun ω x => ∑ k : natBox2D K, 2 * cos2D (k.1.1.toNat, k.1.2.toNat) x * ω k.1 from
      funext fun ω => funext fun x => (Finset.sum_attach (natBox2D K) _).symm]
    have hsum : ∀ s : Finset (natBox2D K), POn 1 (fun ω x => ∑ k ∈ s, 2 * cos2D (k.1.1.toNat, k.1.2.toNat) x * ω k.1) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using hconst 1 (fun _ => 0) continuous_const
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact hadd (hterm a) ih
    exact hsum Finset.univ
  have hwick : ∀ r, POn r (fun ω x => wickPoly r (neuVar m K x) (phiNeu K ω x)) := fun r => by
    induction r using Nat.strong_induction_on with
    | h r ih => match r with
      | 0 => exact hconst 0 (fun _ => 1) continuous_const
      | 1 => exact hphi
      | k + 2 =>
        have h1 := hmul hphi (ih (k + 1) (by omega))
        rw [add_comm 1 (k + 1)] at h1
        have h2 := hmul (hconst 2 (fun x => -(((k + 1 : ℕ) : ℝ) * neuVar m K x))
          ((continuous_const.mul (continuous_neuVar m K)).neg)) (ih k (by omega))
        rw [add_comm 2 k] at h2
        simpa [wickPoly, sub_eq_add_neg, neg_mul] using hadd h1 h2
  obtain ⟨I, c, hd, hc, he⟩ := hwick d
  have hint_c : ∀ α ∈ I, IntegrableOn (fun x => c α x * g x) unitSquare volume := fun α hα => by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn (hc α hα).continuousOn
    refine (integrableOn_const (C := max C 0) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      ((hc α hα).measurable.mul hg_meas).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg_bd x hx)).trans ((by simpa [Real.norm_eq_abs] using hC x hx : |_| ≤ C).trans (le_max_left _ _))
  refine ⟨I, fun α => ∫ x in unitSquare, c α x * g x, hd, fun ω => ?_⟩
  unfold neuWick; simp_rw [he ω, Finset.sum_mul]
  rw [integral_finsetSum I fun α hα => (hint_c α hα).mul_const _ |>.congr (Eventually.of_forall fun _ => by ring)]
  exact Finset.sum_congr rfl fun α _ => by
    rw [show (fun x => c α x * (∏ k : natBox2D K, ω k.1 ^ α k) * g x) =
      fun x => (c α x * g x) * ∏ k : natBox2D K, ω k.1 ^ α k from funext fun _ => by ring, integral_mul_const]

theorem memLp_neuWick (m : ℝ) (hm : 0 < m) (K d : ℕ) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bd : ∀ x ∈ unitSquare, |g x| ≤ 1) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (neuWick m K d g) p (gffMeasure (2 * m) (by positivity)) := by
  have h2m : 0 < 2 * m := by positivity
  obtain ⟨I, c, _, he⟩ := isModePoly_neuWick m K d hg_meas hg_bd
  rw [show neuWick m K d g = fun ω => ∑ α ∈ I, c α * ∏ k : natBox2D K, (ω k.1) ^ (α k) from funext he]
  refine (memLp_finsetSum' (f := fun α (ω : GFFSample) => c α * ∏ k : natBox2D K, (ω k.1) ^ (α k)) I fun α _ => ?_).ae_eq
    (Eventually.of_forall fun ω => by simp [Finset.sum_apply])
  have hprod : ∀ s : Finset (natBox2D K), ∀ q : ℝ≥0∞, q ≠ ∞ →
      MemLp (fun ω : GFFSample => ∏ k ∈ s, (ω k.1) ^ (α k)) q (gffMeasure (2 * m) h2m) := fun s => by
    induction s using Finset.induction_on with
    | empty => intro q _; simpa using memLp_const (1 : ℝ)
    | insert a s ha ih =>
      intro q hq; simp_rw [Finset.prod_insert ha]
      exact memLp_mul_of_all (fun r hr => memLp_pow_of_memLp_all (memLp_gff_eval (2 * m) h2m a.1) (α a) r hr)
        (fun r hr => ih r hr) q hq
  exact (hprod Finset.univ p hp).const_mul (c α)

end

end EverythingIsALie.Bridge.Phi42D
