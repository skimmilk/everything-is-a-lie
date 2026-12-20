/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DWickOrthogonality
import Mathlib.Analysis.MeanInequalities

/-!
# Boolean Hypercube Bonami–Beckner Hypercontractivity and Rademacher Moment Convergence

Establishes the finite-dimensional discrete core of Nelson–Bonami–Beckner Gaussian
hypercontractivity:

1. **Exact two-point Bonami–Beckner (`bonami_beckner_two_point`):** elementary binomial-coefficient
   induction proving `((a + r b)^(2p) + (a - r b)^(2p)) / 2 ≤ (a^2 + b^2)^p` for
   `r = (2p - 1)^(-1/2)` and every `p ≥ 1`.
2. **Boolean hypercube tensorization (`bonami_beckner_bool`, `hypercontractivity_bool_deg`):**
   inductively lifts the two-point bound to `{-1, +1}^N` via Minkowski's inequality and Walsh
   orthogonality, giving `boolAvg N (f^(2p)) ≤ ((2p - 1)^d * boolAvg N (f^2))^p` for every
   Walsh-degree-`≤ d` function `f`.
3. **Rademacher-to-Gaussian moment convergence (`tendsto_boolAvg_radSum_scaled`):** proves
   `E[(S_{K+1} / √(K+1))^r] → E[Z^r]` for every `r : ℕ` via an exact binomial recurrence.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Exact Two-Point Bonami–Beckner Inequality via Binomial Induction -/

private lemma sum_range_two_mul_succ (p : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (2 * p + 1), f j =
      (∑ k ∈ Finset.range (p + 1), f (2 * k)) + ∑ k ∈ Finset.range p, f (2 * k + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show 2 * (p + 1) + 1 = (2 * p + 1) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun k => f (2 * k)) (p + 1), Finset.sum_range_succ (fun k => f (2 * k + 1)) p,
      show 2 * p + 1 + 1 = 2 * (p + 1) by omega]; ring

private lemma avg_add_sub_even_pow (p : ℕ) (x y : ℝ) :
    ((x + y) ^ (2 * p) + (x - y) ^ (2 * p)) / 2 =
      ∑ k ∈ Finset.range (p + 1), ((2 * p).choose (2 * k) : ℝ) * (y ^ 2) ^ k * (x ^ 2) ^ (p - k) := by
  rw [sub_eq_add_neg, add_comm x y, add_comm x (-y), add_pow y x (2 * p), add_pow (-y) x (2 * p),
    ← Finset.sum_add_distrib, sum_range_two_mul_succ,
    Finset.sum_eq_zero (s := Finset.range p) fun k _ => by rw [Odd.neg_pow ⟨k, rfl⟩]; ring, add_zero, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Even.neg_pow ⟨k, by omega⟩, show 2 * p - 2 * k = 2 * (p - k) by omega, pow_mul, pow_mul]; ring

private lemma choose_two_mul_le (p k : ℕ) (_hp : 1 ≤ p) (hk : k ≤ p) :
    (2 * p).choose (2 * k) ≤ (2 * p - 1) ^ k * p.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (2 * p).choose (2 * k + 1) * (2 * k + 1) = (2 * p).choose (2 * k) * (2 * p - 2 * k) := by
      linarith [Nat.choose_succ_right_eq (2 * p) (2 * k)]
    have h2 : (2 * p).choose (2 * k + 2) * (2 * k + 2) = (2 * p).choose (2 * k + 1) * (2 * p - (2 * k + 1)) := by
      linarith [Nat.choose_succ_right_eq (2 * p) (2 * k + 1)]
    have hp' : p.choose (k + 1) * (k + 1) = p.choose k * (p - k) := by linarith [Nat.choose_succ_right_eq p k]
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < (2 * k + 2) * (2 * k + 1))
    have hLHS : (2 * p).choose (2 * (k + 1)) * ((2 * k + 2) * (2 * k + 1)) =
        (2 * p).choose (2 * k) * (2 * (p - k)) * (2 * p - (2 * k + 1)) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, ← mul_assoc, h2, mul_right_comm, h1, show 2 * p - 2 * k = 2 * (p - k) by omega]
    rw [hLHS]
    calc (2 * p).choose (2 * k) * (2 * (p - k)) * (2 * p - (2 * k + 1))
        ≤ ((2 * p - 1) ^ k * p.choose k) * (2 * (p - k)) * (2 * p - (2 * k + 1)) := by gcongr; exact ih (by omega)
      _ = (2 * p - 1) ^ k * (p.choose k * (p - k)) * 2 * (2 * p - (2 * k + 1)) := by ring
      _ = (2 * p - 1) ^ k * (p.choose (k + 1) * (k + 1)) * 2 * (2 * p - (2 * k + 1)) := by rw [← hp']
      _ ≤ (2 * p - 1) ^ k * (p.choose (k + 1) * (k + 1)) * 2 * (2 * p - 1) := by gcongr; omega
      _ = (2 * p - 1) ^ (k + 1) * p.choose (k + 1) * (2 * k + 2) * 1 := by rw [pow_succ]; ring
      _ ≤ (2 * p - 1) ^ (k + 1) * p.choose (k + 1) * (2 * k + 2) * (2 * k + 1) := by gcongr; omega
      _ = (2 * p - 1) ^ (k + 1) * p.choose (k + 1) * ((2 * k + 2) * (2 * k + 1)) := by ring

/-- **Exact two-point Bonami–Beckner inequality** for all even exponents `q = 2p` (`p ≥ 1`). -/
theorem bonami_beckner_two_point (p : ℕ) (hp : 1 ≤ p) (a b : ℝ) :
    ((a + (Real.sqrt (2 * p - 1 : ℝ))⁻¹ * b) ^ (2 * p) +
     (a - (Real.sqrt (2 * p - 1 : ℝ))⁻¹ * b) ^ (2 * p)) / 2 ≤ (a ^ 2 + b ^ 2) ^ p := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h2p1_pos : (0 : ℝ) < (2 * (p : ℝ) - 1) := by linarith
  have hr2 : ((Real.sqrt (2 * (p : ℝ) - 1))⁻¹) ^ 2 = (2 * (p : ℝ) - 1)⁻¹ := by rw [inv_pow, Real.sq_sqrt h2p1_pos.le]
  rw [avg_add_sub_even_pow, add_comm (a ^ 2) (b ^ 2), add_pow]
  refine Finset.sum_le_sum fun k hk => ?_
  have hch : ((2 * p).choose (2 * k) : ℝ) ≤ (2 * (p : ℝ) - 1) ^ k * (p.choose k : ℝ) := by
    rw [← show ((2 * p - 1 : ℕ) : ℝ) = 2 * (p : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ 2 * p)]; push_cast; ring]
    exact_mod_cast choose_two_mul_le p k hp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hcoef : ((2 * p).choose (2 * k) : ℝ) * ((2 * (p : ℝ) - 1)⁻¹) ^ k ≤ (p.choose k : ℝ) := by
    rw [inv_pow]; exact (mul_le_mul_of_nonneg_right hch (by positivity)).trans_eq (by
      rw [mul_comm _ (p.choose k : ℝ), mul_assoc, mul_inv_cancel₀ (pow_ne_zero k h2p1_pos.ne'), mul_one])
  calc ((2 * p).choose (2 * k) : ℝ) * (((Real.sqrt (2 * (p : ℝ) - 1))⁻¹ * b) ^ 2) ^ k * (a ^ 2) ^ (p - k)
      = (((2 * p).choose (2 * k) : ℝ) * ((2 * (p : ℝ) - 1)⁻¹) ^ k) * ((b ^ 2) ^ k * (a ^ 2) ^ (p - k)) := by
          rw [mul_pow, hr2, mul_pow]; ring
    _ ≤ (p.choose k : ℝ) * ((b ^ 2) ^ k * (a ^ 2) ^ (p - k)) :=
          mul_le_mul_of_nonneg_right hcoef (mul_nonneg (pow_nonneg (sq_nonneg b) _) (pow_nonneg (sq_nonneg a) _))
    _ = (b ^ 2) ^ k * (a ^ 2) ^ (p - k) * (p.choose k : ℝ) := by ring

/-! ### 2. Boolean Hypercube Tensorization and Walsh Hypercontractivity -/

/-- Rademacher sign `±1` associated with a boolean coordinate. -/
def rad (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma rad_true : rad true = 1 := rfl
@[simp] lemma rad_false : rad false = -1 := rfl
lemma rad_sq (b : Bool) : rad b * rad b = 1 := by cases b <;> norm_num [rad]
lemma rad_not (b : Bool) : rad (!b) = -rad b := by cases b <;> norm_num [rad]

/-- Uniform average over the Boolean hypercube `{-1, +1}^N`. -/
def boolAvg (N : ℕ) (f : (Fin N → Bool) → ℝ) : ℝ := ((2 : ℝ)⁻¹ ^ N) * ∑ x : Fin N → Bool, f x

lemma boolAvg_const (N : ℕ) (c : ℝ) : boolAvg N (fun _ => c) = c := by
  unfold boolAvg
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]

lemma boolAvg_add (N : ℕ) (f g : (Fin N → Bool) → ℝ) :
    boolAvg N (fun x => f x + g x) = boolAvg N f + boolAvg N g := by unfold boolAvg; rw [Finset.sum_add_distrib, mul_add]
lemma boolAvg_mul_const (N : ℕ) (c : ℝ) (f : (Fin N → Bool) → ℝ) :
    boolAvg N (fun x => c * f x) = c * boolAvg N f := by unfold boolAvg; rw [← Finset.mul_sum]; ring
lemma boolAvg_sum {ι : Type*} (s : Finset ι) (N : ℕ) (f : ι → (Fin N → Bool) → ℝ) :
    boolAvg N (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, boolAvg N (f i) := by unfold boolAvg; rw [Finset.sum_comm, Finset.mul_sum]
lemma boolAvg_mono (N : ℕ) {f g : (Fin N → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : boolAvg N f ≤ boolAvg N g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)
lemma boolAvg_nonneg (N : ℕ) {f : (Fin N → Bool) → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ boolAvg N f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => h x)

private lemma boolAvg_succ (N : ℕ) (f : (Fin (N + 1) → Bool) → ℝ) :
    boolAvg (N + 1) f =
      (boolAvg N (fun y => f (Fin.cons true y)) + boolAvg N (fun y => f (Fin.cons false y))) / 2 := by
  let e : Bool × (Fin N → Bool) ≃ (Fin (N + 1) → Bool) :=
    ⟨fun p => Fin.cons (α := fun _ => Bool) p.1 p.2, fun x => (x 0, Fin.tail x), fun ⟨_, _⟩ => by simp, Fin.cons_self_tail⟩
  have hsum : ∑ x : Fin (N + 1) → Bool, f x =
      (∑ y : Fin N → Bool, f (Fin.cons true y)) + ∑ y : Fin N → Bool, f (Fin.cons false y) := by
    rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]; rfl
  unfold boolAvg; rw [hsum, pow_succ]; ring

/-- Bonami–Beckner noise operator `T_ρ` on `{-1, +1}^N`. -/
def noiseOp (ρ : ℝ) : ∀ N : ℕ, ((Fin N → Bool) → ℝ) → ((Fin N → Bool) → ℝ)
  | 0, f => f
  | N + 1, f => fun x =>
      let A : (Fin N → Bool) → ℝ := fun y => (f (Fin.cons true y) + f (Fin.cons false y)) / 2
      let B : (Fin N → Bool) → ℝ := fun y => (f (Fin.cons true y) - f (Fin.cons false y)) / 2
      noiseOp ρ N A (Fin.tail x) + rad (x 0) * ρ * noiseOp ρ N B (Fin.tail x)

private lemma rpow_inv_boolAvg_add_le {N p : ℕ} (hp : 1 ≤ p) (u v : (Fin N → Bool) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    (boolAvg N (fun x => (u x + v x) ^ p)) ^ ((p : ℝ)⁻¹) ≤
      (boolAvg N (fun x => (u x) ^ p)) ^ ((p : ℝ)⁻¹) +
        (boolAvg N (fun x => (v x) ^ p)) ^ ((p : ℝ)⁻¹) := by
  have hmink := Real.Lp_add_le (s := (Finset.univ : Finset (Fin N → Bool))) (f := u) (g := v)
    (by exact_mod_cast hp : (1 : ℝ) ≤ (p : ℝ))
  simp_rw [one_div, Real.rpow_natCast] at hmink
  have hrew : ∀ w : (Fin N → Bool) → ℝ, (∀ x, 0 ≤ w x) →
      (∑ x : Fin N → Bool, |w x| ^ p) ^ (p : ℝ)⁻¹ = (∑ x : Fin N → Bool, (w x) ^ p) ^ (p : ℝ)⁻¹ :=
    fun w hw => by congr 1; exact Finset.sum_congr rfl fun x _ => by rw [abs_of_nonneg (hw x)]
  rw [hrew _ (fun x => add_nonneg (hu x) (hv x)), hrew _ hu, hrew _ hv] at hmink
  have hscale := mul_le_mul_of_nonneg_left hmink
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N) (p : ℝ)⁻¹)
  rwa [mul_add, ← Real.mul_rpow (by positivity) (Finset.sum_nonneg fun x _ => pow_nonneg (add_nonneg (hu x) (hv x)) p),
    ← Real.mul_rpow (by positivity) (Finset.sum_nonneg fun x _ => pow_nonneg (hu x) p),
    ← Real.mul_rpow (by positivity) (Finset.sum_nonneg fun x _ => pow_nonneg (hv x) p)] at hscale

/-- **Exact Boolean hypercube Bonami–Beckner hypercontractivity** for all `N : ℕ` and `p ≥ 1`. -/
theorem bonami_beckner_bool (N p : ℕ) (hp : 1 ≤ p) (f : (Fin N → Bool) → ℝ) :
    boolAvg N (fun x => (noiseOp (Real.sqrt (2 * p - 1 : ℝ))⁻¹ N f x) ^ (2 * p)) ≤
      (boolAvg N (fun x => (f x) ^ 2)) ^ p := by
  set ρ : ℝ := (Real.sqrt (2 * p - 1 : ℝ))⁻¹
  induction N with
  | zero =>
    have h0 : ∀ g : (Fin 0 → Bool) → ℝ, boolAvg 0 g = g Fin.elim0 := fun g => by
      unfold boolAvg; rw [pow_zero, one_mul, Fintype.sum_unique]; rfl
    rw [h0, h0, noiseOp, pow_mul]
  | succ N ih =>
    let A : (Fin N → Bool) → ℝ := fun y => (f (Fin.cons true y) + f (Fin.cons false y)) / 2
    let B : (Fin N → Bool) → ℝ := fun y => (f (Fin.cons true y) - f (Fin.cons false y)) / 2
    let g₀ : (Fin N → Bool) → ℝ := noiseOp ρ N A
    let g₁ : (Fin N → Bool) → ℝ := noiseOp ρ N B
    have hstep1 : boolAvg (N + 1) (fun x => (noiseOp ρ (N + 1) f x) ^ (2 * p)) ≤
        boolAvg N (fun y => ((g₀ y) ^ 2 + (g₁ y) ^ 2) ^ p) := by
      rw [boolAvg_succ, ← boolAvg_add, show (boolAvg N (fun y =>
          (noiseOp ρ (N + 1) f (Fin.cons true y)) ^ (2 * p) +
          (noiseOp ρ (N + 1) f (Fin.cons false y)) ^ (2 * p))) / 2 =
          boolAvg N (fun y => ((g₀ y + ρ * g₁ y) ^ (2 * p) + (g₀ y - ρ * g₁ y) ^ (2 * p)) / 2) by
        rw [div_eq_inv_mul, ← boolAvg_mul_const]
        congr 1; ext y; simp only [noiseOp, Fin.cons_zero, Fin.tail_cons, rad_true, rad_false, g₀, g₁, A, B]; ring]
      exact boolAvg_mono N fun y => bonami_beckner_two_point p hp (g₀ y) (g₁ y)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hmink := rpow_inv_boolAvg_add_le hp (fun y => (g₀ y) ^ 2) (fun y => (g₁ y) ^ 2)
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    have hpow2 : ∀ h : (Fin N → Bool) → ℝ, (fun y => ((h y) ^ 2) ^ p) = fun y => (h y) ^ (2 * p) :=
      fun _ => funext fun _ => by rw [← pow_mul]
    rw [hpow2 g₀, hpow2 g₁] at hmink
    have hIH : ∀ h : (Fin N → Bool) → ℝ,
        (boolAvg N (fun y => (noiseOp ρ N h y) ^ (2 * p))) ^ (p : ℝ)⁻¹ ≤ boolAvg N (fun y => (h y) ^ 2) := fun h => by
      calc (boolAvg N (fun y => (noiseOp ρ N h y) ^ (2 * p))) ^ (p : ℝ)⁻¹
          ≤ ((boolAvg N (fun y => (h y) ^ 2)) ^ p) ^ (p : ℝ)⁻¹ :=
            Real.rpow_le_rpow (boolAvg_nonneg N fun _ => by rw [pow_mul]; positivity) (ih h) (by positivity)
        _ = boolAvg N (fun y => (h y) ^ 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (boolAvg_nonneg N fun _ => sq_nonneg _),
              mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
    have hAB : boolAvg N (fun y => (A y) ^ 2) + boolAvg N (fun y => (B y) ^ 2) =
        boolAvg (N + 1) (fun x => (f x) ^ 2) := by
      rw [← boolAvg_add, boolAvg_succ, ← boolAvg_add, div_eq_inv_mul, ← boolAvg_mul_const]
      congr 1; ext y; dsimp only [A, B]; ring
    have hnn : 0 ≤ boolAvg N (fun y => ((g₀ y) ^ 2 + (g₁ y) ^ 2) ^ p) :=
      boolAvg_nonneg N fun _ => pow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) p
    refine hstep1.trans ?_
    calc boolAvg N (fun y => ((g₀ y) ^ 2 + (g₁ y) ^ 2) ^ p)
        = ((boolAvg N (fun y => ((g₀ y) ^ 2 + (g₁ y) ^ 2) ^ p)) ^ (p : ℝ)⁻¹) ^ p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
      _ ≤ (boolAvg (N + 1) (fun x => (f x) ^ 2)) ^ p :=
          pow_le_pow_left₀ (Real.rpow_nonneg hnn _) (by linarith [hIH A, hIH B]) p

/-- Walsh character `χ_S(x) = ∏_{i ∈ S} rad(x i)` on `{-1, +1}^N`. -/
def walsh {N : ℕ} (S : Finset (Fin N)) (x : Fin N → Bool) : ℝ :=
  ∏ i ∈ S, rad (x i)

private lemma noiseOp_add (ρ : ℝ) (N : ℕ) (f g : (Fin N → Bool) → ℝ) :
    noiseOp ρ N (fun x => f x + g x) = fun x => noiseOp ρ N f x + noiseOp ρ N g x := by
  induction N with
  | zero => rfl
  | succ N ih =>
    ext x; simp only [noiseOp]
    rw [show (fun y => (f (Fin.cons true y) + g (Fin.cons true y) + (f (Fin.cons false y) + g (Fin.cons false y))) / 2) =
        fun y => (f (Fin.cons true y) + f (Fin.cons false y)) / 2 + (g (Fin.cons true y) + g (Fin.cons false y)) / 2 from
      funext fun _ => by ring,
      show (fun y => (f (Fin.cons true y) + g (Fin.cons true y) - (f (Fin.cons false y) + g (Fin.cons false y))) / 2) =
        fun y => (f (Fin.cons true y) - f (Fin.cons false y)) / 2 + (g (Fin.cons true y) - g (Fin.cons false y)) / 2 from
      funext fun _ => by ring, ih, ih]; ring

private lemma noiseOp_smul (ρ : ℝ) (N : ℕ) (c : ℝ) (f : (Fin N → Bool) → ℝ) :
    noiseOp ρ N (fun x => c * f x) = fun x => c * noiseOp ρ N f x := by
  induction N with
  | zero => rfl
  | succ N ih =>
    ext x; simp only [noiseOp]
    rw [show (fun y => (c * f (Fin.cons true y) + c * f (Fin.cons false y)) / 2) =
        fun y => c * ((f (Fin.cons true y) + f (Fin.cons false y)) / 2) from funext fun _ => by ring,
      show (fun y => (c * f (Fin.cons true y) - c * f (Fin.cons false y)) / 2) =
        fun y => c * ((f (Fin.cons true y) - f (Fin.cons false y)) / 2) from funext fun _ => by ring,
      ih, ih]; ring

private lemma noiseOp_sum {ι : Type*} (s : Finset ι) (ρ : ℝ) (N : ℕ)
    (f : ι → (Fin N → Bool) → ℝ) :
    noiseOp ρ N (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, noiseOp ρ N (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using noiseOp_smul ρ N 0 (fun _ => 0)
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [noiseOp_add, ih]

private lemma walsh_cons {N : ℕ} (S : Finset (Fin (N + 1))) (b : Bool) (y : Fin N → Bool) :
    walsh S (Fin.cons (α := fun _ => Bool) b y) =
      (if (0 : Fin (N + 1)) ∈ S then rad b else 1) *
        walsh (S.preimage Fin.succ fun _ _ _ _ h => Fin.succ_injective _ h) y := by
  classical
  unfold walsh
  have hprod : ∏ j ∈ S.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h), rad (y j) =
      ∏ i ∈ S.erase 0, rad (Fin.cons (α := fun _ => Bool) b y i) := by
    refine Finset.prod_nbij Fin.succ (fun j hj => Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_preimage.mp hj⟩)
      (fun _ _ _ _ h => Fin.succ_injective _ h) ?_ (fun j _ => by simp [Fin.cons_succ])
    intro i hi
    have hi' := Finset.mem_erase.mp (Finset.mem_coe.mp hi)
    exact ⟨i.pred hi'.1, Finset.mem_coe.mpr (Finset.mem_preimage.mpr (by simpa [Fin.succ_pred] using hi'.2)),
      Fin.succ_pred i hi'.1⟩
  by_cases h0 : (0 : Fin (N + 1)) ∈ S
  · rw [if_pos h0, ← Finset.mul_prod_erase S _ h0, Fin.cons_zero, hprod]
  · rw [if_neg h0, one_mul, hprod, Finset.erase_eq_of_notMem h0]

private lemma card_preimage_succ {N : ℕ} (S : Finset (Fin (N + 1))) :
    S.card = (if (0 : Fin (N + 1)) ∈ S then 1 else 0) +
      (S.preimage Fin.succ fun _ _ _ _ h => Fin.succ_injective _ h).card := by
  classical
  have heq : (S.preimage Fin.succ fun _ _ _ _ h => Fin.succ_injective _ h).card = (S.erase 0).card := by
    refine Finset.card_bij (fun j _ => j.succ)
      (fun j hj => Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_preimage.mp hj⟩)
      (fun _ _ _ _ h => Fin.succ_injective _ h) fun i hi => ?_
    have hi' := Finset.mem_erase.mp hi
    exact ⟨i.pred hi'.1, Finset.mem_preimage.mpr (by simpa [Fin.succ_pred] using hi'.2), Fin.succ_pred i hi'.1⟩
  by_cases h0 : (0 : Fin (N + 1)) ∈ S
  · rw [if_pos h0, heq, Finset.card_erase_of_mem h0]; have := Finset.card_pos.mpr ⟨0, h0⟩; omega
  · rw [if_neg h0, zero_add, heq, Finset.erase_eq_of_notMem h0]

private lemma noiseOp_walsh (ρ : ℝ) (N : ℕ) (S : Finset (Fin N)) :
    noiseOp ρ N (walsh S) = fun x => ρ ^ S.card * walsh S x := by
  induction N with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S; subst hS; ext x; simp [noiseOp, walsh]
  | succ N ih =>
    let S' := S.preimage Fin.succ fun _ _ _ _ h => Fin.succ_injective _ h
    have hzero : noiseOp ρ N (fun _ => 0) = fun _ => 0 := by simpa using noiseOp_smul ρ N 0 (fun _ => 0)
    ext x; have hcard := card_preimage_succ S
    conv_rhs => rw [← Fin.cons_self_tail x, walsh_cons]
    simp only [noiseOp]
    by_cases h0 : (0 : Fin (N + 1)) ∈ S
    · rw [show (fun y => (walsh S (Fin.cons true y) + walsh S (Fin.cons false y)) / 2) = fun _ => 0 from
          funext fun y => by simp [walsh_cons, h0],
        show (fun y => (walsh S (Fin.cons true y) - walsh S (Fin.cons false y)) / 2) = walsh S' from
          funext fun y => by simp [walsh_cons, h0, S'],
        hzero, ih S', if_pos h0, hcard, if_pos h0, pow_add, pow_one]; ring
    · rw [show (fun y => (walsh S (Fin.cons true y) + walsh S (Fin.cons false y)) / 2) = walsh S' from
          funext fun y => by simp [walsh_cons, h0, S'],
        show (fun y => (walsh S (Fin.cons true y) - walsh S (Fin.cons false y)) / 2) = fun _ => 0 from
          funext fun y => by simp [walsh_cons, h0],
        hzero, ih S', if_neg h0, hcard, if_neg h0, zero_add]; ring

private lemma boolAvg_walsh_mul (N : ℕ) (S T : Finset (Fin N)) :
    boolAvg N (fun x => walsh S x * walsh T x) = if S = T then 1 else 0 := by
  induction N with
  | zero => rw [Finset.eq_empty_of_isEmpty S, Finset.eq_empty_of_isEmpty T]; simp [boolAvg, walsh]
  | succ N ih =>
    let S' := S.preimage Fin.succ fun _ _ _ _ h => Fin.succ_injective _ h
    let T' := T.preimage Fin.succ fun _ _ _ _ h => Fin.succ_injective _ h
    have hST : S = T ↔ ((0 : Fin (N + 1)) ∈ S ↔ (0 : Fin (N + 1)) ∈ T) ∧ S' = T' :=
      ⟨fun h => by subst h; exact ⟨Iff.rfl, rfl⟩, fun ⟨h0, h'⟩ => Finset.ext (Fin.cases h0 fun j =>
        Finset.mem_preimage.symm.trans ((Finset.ext_iff.mp h' j).trans Finset.mem_preimage))⟩
    rw [boolAvg_succ]; simp_rw [walsh_cons]
    by_cases h0S : (0 : Fin (N + 1)) ∈ S <;> by_cases h0T : (0 : Fin (N + 1)) ∈ T
    · simp only [h0S, h0T, ↓reduceIte, rad_true, rad_false, one_mul, neg_mul, mul_neg, neg_neg]
      rw [ih S' T', add_self_div_two]; by_cases h' : S' = T' <;> simp [h', hST, h0S, h0T]
    · simp only [h0S, h0T, ↓reduceIte, rad_true, rad_false, one_mul, neg_mul, if_neg (show S ≠ T from fun h => h0T (h ▸ h0S))]
      rw [show (fun y => -(walsh S' y * walsh T' y)) = fun y => (-1 : ℝ) * (walsh S' y * walsh T' y) from
        funext fun _ => by ring, boolAvg_mul_const]; ring
    · simp only [h0S, h0T, ↓reduceIte, rad_true, rad_false, one_mul, if_neg (show S ≠ T from fun h => h0S (h.symm ▸ h0T))]
      rw [show (fun y => walsh S' y * (-1 * walsh T' y)) = fun y => (-1 : ℝ) * (walsh S' y * walsh T' y) from
        funext fun _ => by ring, boolAvg_mul_const]; ring
    · simp only [h0S, h0T, ↓reduceIte, one_mul]
      rw [ih S' T', add_self_div_two]; by_cases h' : S' = T' <;> simp [h', hST, h0S, h0T]

/-- A function on `{-1, +1}^N` of Walsh degree at most `d`. -/
def IsDegWalsh (N d : ℕ) (f : (Fin N → Bool) → ℝ) : Prop :=
  ∃ c : Finset (Fin N) → ℝ, (∀ S : Finset (Fin N), d < S.card → c S = 0) ∧
    ∀ x : Fin N → Bool, f x = ∑ S : Finset (Fin N), c S * walsh S x

/-- **Sharp Boolean hypercube hypercontractivity for degree-`≤ d` Walsh polynomials.** -/
theorem hypercontractivity_bool_deg (N d p : ℕ) (hp : 1 ≤ p) {f : (Fin N → Bool) → ℝ}
    (hf : IsDegWalsh N d f) :
    boolAvg N (fun x => (f x) ^ (2 * p)) ≤
      ((2 * p - 1 : ℝ) ^ d * boolAvg N (fun x => (f x) ^ 2)) ^ p := by
  obtain ⟨c, hdeg, hf_eq⟩ := hf
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h2p1_ge : (1 : ℝ) ≤ 2 * (p : ℝ) - 1 := by linarith
  have h2p1_pos : (0 : ℝ) < 2 * (p : ℝ) - 1 := by linarith
  set ρ : ℝ := (Real.sqrt (2 * p - 1 : ℝ))⁻¹
  have hρ_ne : ρ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr h2p1_pos).ne'
  have hρ_inv_sq : (ρ⁻¹) ^ 2 = 2 * (p : ℝ) - 1 := by simp only [ρ, inv_inv, Real.sq_sqrt h2p1_pos.le]
  let g : (Fin N → Bool) → ℝ := fun x => ∑ S : Finset (Fin N), (ρ⁻¹ ^ S.card * c S) * walsh S x
  have hTg : noiseOp ρ N g = f := by
    ext x
    rw [show g = fun x => ∑ S : Finset (Fin N), (fun y => (ρ⁻¹ ^ S.card * c S) * walsh S y) x from rfl,
      noiseOp_sum, hf_eq]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [noiseOp_smul, noiseOp_walsh]
    calc (ρ⁻¹ ^ S.card * c S) * (ρ ^ S.card * walsh S x)
        = (ρ⁻¹ * ρ) ^ S.card * (c S * walsh S x) := by rw [mul_pow]; ring
      _ = c S * walsh S x := by rw [inv_mul_cancel₀ hρ_ne, one_pow, one_mul]
  have hL2 : ∀ a : Finset (Fin N) → ℝ,
      boolAvg N (fun x => (∑ S : Finset (Fin N), a S * walsh S x) ^ 2) =
        ∑ S : Finset (Fin N), (a S) ^ 2 := fun a => by
    rw [show (fun x => (∑ S : Finset (Fin N), a S * walsh S x) ^ 2) =
        fun x => ∑ S : Finset (Fin N), ∑ T : Finset (Fin N), (a S * a T) * (walsh S x * walsh T x) from
      funext fun x => by
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring,
      boolAvg_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [boolAvg_sum]
    simp_rw [boolAvg_mul_const, boolAvg_walsh_mul]
    simp [sq]
  have hbb := bonami_beckner_bool N p hp g; rw [hTg] at hbb
  refine hbb.trans (pow_le_pow_left₀ (boolAvg_nonneg N fun _ => sq_nonneg _) ?_ p)
  rw [hL2 (fun S => ρ⁻¹ ^ S.card * c S),
    show boolAvg N (fun x => (f x) ^ 2) = boolAvg N (fun x => (∑ S : Finset (Fin N), c S * walsh S x) ^ 2) by
      congr 1; ext x; rw [hf_eq], hL2 c, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hSd : S.card ≤ d
  · rw [mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul, hρ_inv_sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2p1_ge hSd) (sq_nonneg _)
  · rw [hdeg S (by omega)]; simp

lemma isDegWalsh_zero (N d : ℕ) : IsDegWalsh N d (fun _ => 0) := ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩
lemma isDegWalsh_const (N d : ℕ) (a : ℝ) : IsDegWalsh N d (fun _ => a) :=
  ⟨fun S => if S = ∅ then a else 0, fun S hS => by simp [show S ≠ ∅ from fun h => by subst h; simp at hS], fun _ => by simp [walsh]⟩
lemma isDegWalsh_rad (N : ℕ) (i : Fin N) : IsDegWalsh N 1 (fun x => rad (x i)) :=
  ⟨fun S => if S = {i} then 1 else 0, fun S hS => by simp [show S ≠ {i} from fun h => by subst h; simp at hS], fun _ => by simp [walsh]⟩
lemma isDegWalsh_add {N d : ℕ} {f g : (Fin N → Bool) → ℝ} (hf : IsDegWalsh N d f) (hg : IsDegWalsh N d g) :
    IsDegWalsh N d (fun x => f x + g x) := by
  obtain ⟨cf, hdf, hfe⟩ := hf; obtain ⟨cg, hdg, hge⟩ := hg
  exact ⟨fun S => cf S + cg S, fun S hS => by dsimp only; rw [hdf S hS, hdg S hS, add_zero],
    fun x => by dsimp only; rw [hfe, hge, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring⟩
lemma isDegWalsh_smul {N d : ℕ} (a : ℝ) {f : (Fin N → Bool) → ℝ} (hf : IsDegWalsh N d f) :
    IsDegWalsh N d (fun x => a * f x) := by
  obtain ⟨cf, hdf, hfe⟩ := hf
  exact ⟨fun S => a * cf S, fun S hS => by dsimp only; rw [hdf S hS, mul_zero],
    fun x => by dsimp only; rw [hfe, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring⟩
lemma isDegWalsh_mono {N d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {f : (Fin N → Bool) → ℝ} (hf : IsDegWalsh N d₁ f) :
    IsDegWalsh N d₂ f := by obtain ⟨c, hdeg, heq⟩ := hf; exact ⟨c, fun S hS => hdeg S (by omega), heq⟩
lemma isDegWalsh_sum {ι : Type*} (s : Finset ι) {N d : ℕ} {f : ι → (Fin N → Bool) → ℝ}
    (hf : ∀ i ∈ s, IsDegWalsh N d (f i)) : IsDegWalsh N d (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDegWalsh_zero N d
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact isDegWalsh_add (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma walsh_mul_walsh {N : ℕ} (S T : Finset (Fin N)) (x : Fin N → Bool) :
    walsh S x * walsh T x = walsh (symmDiff S T) x := by
  classical
  unfold walsh
  have hS : ∏ i ∈ S, rad (x i) = (∏ i ∈ S \ T, rad (x i)) * ∏ i ∈ S ∩ T, rad (x i) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have hT : ∏ i ∈ T, rad (x i) = (∏ i ∈ T \ S, rad (x i)) * ∏ i ∈ S ∩ T, rad (x i) := by
    rw [Finset.inter_comm S T, ← Finset.prod_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
  have hSD : ∏ i ∈ symmDiff S T, rad (x i) = (∏ i ∈ S \ T, rad (x i)) * ∏ i ∈ T \ S, rad (x i) := by
    rw [Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]
  have hsq : (∏ i ∈ S ∩ T, rad (x i)) * (∏ i ∈ S ∩ T, rad (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ => rad_sq (x i)
  rw [hS, hT, hSD]; linear_combination (∏ i ∈ S \ T, rad (x i)) * (∏ i ∈ T \ S, rad (x i)) * hsq

lemma isDegWalsh_mul {N d₁ d₂ : ℕ} {f g : (Fin N → Bool) → ℝ} (hf : IsDegWalsh N d₁ f) (hg : IsDegWalsh N d₂ g) :
    IsDegWalsh N (d₁ + d₂) (fun x => f x * g x) := by
  classical
  obtain ⟨cf, hdf, hfe⟩ := hf; obtain ⟨cg, hdg, hge⟩ := hg
  rw [show (fun x => f x * g x) =
      fun x => ∑ S : Finset (Fin N), ∑ T : Finset (Fin N), (cf S * cg T) * walsh (symmDiff S T) x from by
    ext x; rw [hfe, hge, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [← walsh_mul_walsh]; ring]
  refine isDegWalsh_sum Finset.univ fun S _ => isDegWalsh_sum Finset.univ fun T _ => ?_
  by_cases hS : S.card ≤ d₁
  · by_cases hT : T.card ≤ d₂
    · refine isDegWalsh_smul _ ⟨fun U => if U = symmDiff S T then 1 else 0, fun U hU => ?_, fun _ => by simp⟩
      have hcard : (symmDiff S T).card ≤ d₁ + d₂ := by
        rw [Finset.symmDiff_def]
        exact (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_le_card Finset.sdiff_subset).trans hS)
          ((Finset.card_le_card Finset.sdiff_subset).trans hT))
      simp [show U ≠ symmDiff S T from fun h => by subst h; omega]
    · rw [hdg T (by omega), mul_zero]; simpa using isDegWalsh_zero N (d₁ + d₂)
  · rw [hdf S (by omega), zero_mul]; simpa using isDegWalsh_zero N (d₁ + d₂)

lemma isDegWalsh_pow {N d : ℕ} {f : (Fin N → Bool) → ℝ} (hf : IsDegWalsh N d f) (k : ℕ) :
    IsDegWalsh N (k * d) (fun x => (f x) ^ k) := by
  induction k with | zero => simpa using isDegWalsh_const N 0 1 | succ k ih => rw [Nat.succ_mul]; simpa [pow_succ] using isDegWalsh_mul ih hf

lemma isDegWalsh_prod {ι : Type*} (s : Finset ι) {N : ℕ} {d : ι → ℕ} {f : ι → (Fin N → Bool) → ℝ}
    (hf : ∀ i ∈ s, IsDegWalsh N (d i) (f i)) : IsDegWalsh N (∑ i ∈ s, d i) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDegWalsh_const N 0 1
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact isDegWalsh_mul (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### 3. 1D Rademacher-to-Gaussian Moment Convergence via Binomial Recurrence -/

/-- Sum of `K` Rademacher coordinates on `{-1, +1}^K`. -/
def radSum (K : ℕ) (y : Fin K → Bool) : ℝ := ∑ i : Fin K, rad (y i)

private lemma boolAvg_radSum_odd (K s : ℕ) : boolAvg K (fun y => (radSum K y) ^ (2 * s + 1)) = 0 := by
  let flip : (Fin K → Bool) ≃ (Fin K → Bool) :=
    ⟨fun y i => !(y i), fun y i => !(y i), fun _ => funext fun _ => Bool.not_not _, fun _ => funext fun _ => Bool.not_not _⟩
  have hneg : boolAvg K (fun y => (radSum K y) ^ (2 * s + 1)) = -boolAvg K (fun y => (radSum K y) ^ (2 * s + 1)) := by
    unfold boolAvg
    conv_lhs => rw [← Fintype.sum_equiv flip (fun y => (radSum K (flip y)) ^ (2 * s + 1)) _ (fun _ => rfl)]
    simp_rw [show ∀ y, (radSum K (flip y)) ^ (2 * s + 1) = -(radSum K y) ^ (2 * s + 1) from fun y => by
      rw [show radSum K (flip y) = -radSum K y by simp [radSum, flip, rad_not, Finset.sum_neg_distrib], Odd.neg_pow ⟨s, rfl⟩],
      Finset.sum_neg_distrib, mul_neg]
  linarith

private lemma odd_pow_diff_div_two (s : ℕ) (t : ℝ) :
    ((1 + t) ^ (2 * s + 1) - (-1 + t) ^ (2 * s + 1)) / 2 =
      ∑ l ∈ Finset.range (s + 1), (((2 * s + 1).choose (2 * l + 1) : ℕ) : ℝ) * t ^ (2 * (s - l)) := by
  rw [add_pow 1 t (2 * s + 1), add_pow (-1) t (2 * s + 1), ← Finset.sum_sub_distrib,
    show 2 * s + 1 + 1 = (2 * s + 1) + 1 by omega, Finset.sum_range_succ, sum_range_two_mul_succ,
    Finset.sum_eq_zero (s := Finset.range (s + 1)) fun l _ => by rw [Even.neg_one_pow ⟨l, by omega⟩, one_pow]; ring,
    zero_add, ← Finset.sum_range_succ (fun l =>
      (1 : ℝ) ^ (2 * l + 1) * t ^ (2 * s + 1 - (2 * l + 1)) * ((2 * s + 1).choose (2 * l + 1) : ℝ) -
      (-1 : ℝ) ^ (2 * l + 1) * t ^ (2 * s + 1 - (2 * l + 1)) * ((2 * s + 1).choose (2 * l + 1) : ℝ)) s, Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [Odd.neg_one_pow ⟨l, rfl⟩, one_pow, show 2 * s + 1 - (2 * l + 1) = 2 * (s - l) by omega]; ring

private lemma boolAvg_radSum_even_recurrence (K s : ℕ) :
    boolAvg (K + 1) (fun y => (radSum (K + 1) y) ^ (2 * (s + 1))) =
      ((K + 1 : ℕ) : ℝ) * ∑ l ∈ Finset.range (s + 1),
        (((2 * s + 1).choose (2 * l + 1) : ℕ) : ℝ) * boolAvg K (fun z => (radSum K z) ^ (2 * (s - l))) := by
  rw [show (fun y : Fin (K + 1) → Bool => (radSum (K + 1) y) ^ (2 * (s + 1))) =
      fun y => ∑ i : Fin (K + 1), rad (y i) * (radSum (K + 1) y) ^ (2 * s + 1) from
    funext fun y => by rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, pow_succ', radSum, Finset.sum_mul], boolAvg_sum]
  have hsym : ∀ i : Fin (K + 1), boolAvg (K + 1) (fun y => rad (y i) * (radSum (K + 1) y) ^ (2 * s + 1)) =
      boolAvg (K + 1) (fun y => rad (y 0) * (radSum (K + 1) y) ^ (2 * s + 1)) := fun i => by
    let sw := Equiv.piCongrLeft' (fun _ : Fin (K + 1) => Bool) (Equiv.swap (0 : Fin (K + 1)) i)
    unfold boolAvg; congr 1
    refine Fintype.sum_equiv sw _ _ fun y => ?_
    have hsum_eq : radSum (K + 1) (sw y) = radSum (K + 1) y :=
      Fintype.sum_equiv (Equiv.swap (0 : Fin (K + 1)) i) _ _ fun j => by simp [sw, Equiv.piCongrLeft']
    rw [hsum_eq]; simp [sw, Equiv.piCongrLeft']
  rw [Finset.sum_congr rfl fun i _ => hsym i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1; rw [boolAvg_succ]
  simp_rw [Fin.cons_zero, show ∀ (b : Bool) (z : Fin K → Bool), radSum (K + 1) (Fin.cons b z) = rad b + radSum K z from
    fun _ _ => by simp [radSum, Fin.sum_univ_succ], rad_true, rad_false, one_mul, neg_mul]
  rw [show (boolAvg K (fun z => (1 + radSum K z) ^ (2 * s + 1)) +
      boolAvg K (fun z => -(1 * (-1 + radSum K z) ^ (2 * s + 1)))) / 2 =
      boolAvg K (fun z => ((1 + radSum K z) ^ (2 * s + 1) - (-1 + radSum K z) ^ (2 * s + 1)) / 2) by
    rw [← boolAvg_add, div_eq_inv_mul, ← boolAvg_mul_const]; congr 1; ext z; ring]
  simp_rw [odd_pow_diff_div_two]; rw [boolAvg_sum]
  exact Finset.sum_congr rfl fun l _ => boolAvg_mul_const K _ _

private lemma integral_gaussianReal_std_odd (s : ℕ) : ∫ z : ℝ, z ^ (2 * s + 1) ∂gaussianReal 0 1 = 0 := by
  induction s with
  | zero => simp [integral_id_gaussianReal]
  | succ s ih => rw [show 2 * (s + 1) + 1 = (2 * s + 2) + 1 by omega, integral_gaussianReal_pow_succ (v := 1) one_ne_zero]; simp [ih]

private lemma integral_gaussianReal_std_even_succ (s : ℕ) :
    ∫ z : ℝ, z ^ (2 * (s + 1)) ∂gaussianReal 0 1 = (2 * s + 1 : ℝ) * ∫ z : ℝ, z ^ (2 * s) ∂gaussianReal 0 1 := by
  rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, integral_gaussianReal_pow_succ (v := 1) one_ne_zero]; simp

private lemma tendsto_nat_div_succ_pow (m : ℕ) : Tendsto (fun K : ℕ => ((K : ℝ) / ((K : ℝ) + 1)) ^ m) atTop (nhds 1) := by
  have h1 : Tendsto (fun K : ℕ => (K : ℝ) / ((K : ℝ) + 1)) atTop (nhds 1) := by
    rw [show (fun K : ℕ => (K : ℝ) / ((K : ℝ) + 1)) = fun K : ℕ => 1 - ((K : ℝ) + 1)⁻¹ from
      funext fun K => by field_simp [(by positivity : (K : ℝ) + 1 ≠ 0)]; ring]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  simpa using h1.pow m

private lemma tendsto_nat_pow_div_succ_pow_zero {a b : ℕ} (hab : a < b) :
    Tendsto (fun K : ℕ => (K : ℝ) ^ a / ((K : ℝ) + 1) ^ b) atTop (nhds 0) := by
  refine squeeze_zero (fun K => by positivity) (fun K => ?_)
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  dsimp only [Function.comp_apply]
  have hK : (K : ℝ) ^ a ≤ ((K : ℝ) + 1) ^ (b - 1) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg K) (by linarith) a).trans (pow_le_pow_right₀ (by linarith) (by omega))
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((K : ℝ) + 1) ^ b), inv_mul_eq_div,
    show ((K : ℝ) + 1) ^ b = ((K : ℝ) + 1) ^ (b - 1) * ((K : ℝ) + 1) by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  field_simp [(by positivity : (K : ℝ) + 1 ≠ 0)]; exact hK

/-- **1D Rademacher-to-Gaussian moment convergence:** for every `r : ℕ`,
`E[(S_{K+1} / √(K+1))^r] → E[Z^r]` as `K → ∞`. -/
theorem tendsto_boolAvg_radSum_scaled (r : ℕ) :
    Tendsto (fun K : ℕ => boolAvg (K + 1) (fun y => ((Real.sqrt ((K : ℝ) + 1))⁻¹ * radSum (K + 1) y) ^ r))
      atTop (nhds (∫ z : ℝ, z ^ r ∂gaussianReal 0 1)) := by
  rcases Nat.even_or_odd r with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · rw [← two_mul]
    simp_rw [show ∀ K : ℕ, boolAvg (K + 1) (fun y => ((Real.sqrt ((K : ℝ) + 1))⁻¹ * radSum (K + 1) y) ^ (2 * s)) =
        boolAvg (K + 1) (fun y => (radSum (K + 1) y) ^ (2 * s)) / ((K : ℝ) + 1) ^ s from fun K => by
      rw [show (fun y => ((Real.sqrt ((K : ℝ) + 1))⁻¹ * radSum (K + 1) y) ^ (2 * s)) =
          fun y => (((K : ℝ) + 1) ^ s)⁻¹ * (radSum (K + 1) y) ^ (2 * s) from funext fun _ => by
            rw [mul_pow, pow_mul, inv_pow, Real.sq_sqrt (by positivity), inv_pow], boolAvg_mul_const, div_eq_inv_mul]]
    induction s using Nat.strong_induction_on with
    | h s ih =>
      cases s with
      | zero => simp [boolAvg_const]
      | succ s =>
        have hstep : ∀ᶠ K : ℕ in atTop,
            boolAvg (K + 1) (fun y => (radSum (K + 1) y) ^ (2 * (s + 1))) / ((K : ℝ) + 1) ^ (s + 1) =
              ∑ l ∈ Finset.range (s + 1), (((2 * s + 1).choose (2 * l + 1) : ℕ) : ℝ) *
                (((K : ℝ) ^ (s - l) / ((K : ℝ) + 1) ^ s) * (boolAvg K (fun z => (radSum K z) ^ (2 * (s - l))) / (K : ℝ) ^ (s - l))) := by
          filter_upwards [eventually_ge_atTop 1] with K hK
          have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
          have hK1pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
          rw [boolAvg_radSum_even_recurrence, Nat.cast_add, Nat.cast_one, pow_succ', mul_div_mul_left _ _ hK1pos.ne', Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => by field_simp [hKpos.ne', hK1pos.ne']
        refine Tendsto.congr' (hstep.mono fun _ h => h.symm) ?_
        rw [integral_gaussianReal_std_even_succ]
        have hlim : Tendsto (fun K : ℕ => ∑ l ∈ Finset.range (s + 1), (((2 * s + 1).choose (2 * l + 1) : ℕ) : ℝ) *
              (((K : ℝ) ^ (s - l) / ((K : ℝ) + 1) ^ s) * (boolAvg K (fun z => (radSum K z) ^ (2 * (s - l))) / (K : ℝ) ^ (s - l))))
            atTop (nhds (∑ l ∈ Finset.range (s + 1), if l = 0 then (2 * s + 1 : ℝ) * ∫ z : ℝ, z ^ (2 * s) ∂gaussianReal 0 1 else 0)) := by
          refine tendsto_finsetSum _ fun l hl => ?_
          have hshift : Tendsto (fun K : ℕ => boolAvg K (fun z => (radSum K z) ^ (2 * (s - l))) / (K : ℝ) ^ (s - l))
              atTop (nhds (∫ z : ℝ, z ^ (2 * (s - l)) ∂gaussianReal 0 1)) := by
            rw [← tendsto_add_atTop_iff_nat 1]; simpa [Nat.cast_add, Nat.cast_one] using ih (s - l) (by omega)
          by_cases hl0 : l = 0
          · subst hl0; simp only [Nat.sub_zero, ↓reduceIte]
            rw [show (((2 * s + 1).choose 1 : ℕ) : ℝ) = 2 * (s : ℝ) + 1 by rw [Nat.choose_one_right]; push_cast; ring]
            simpa [one_mul, div_pow] using tendsto_const_nhds.mul ((tendsto_nat_div_succ_pow s).mul hshift)
          · rw [if_neg hl0]
            simpa using tendsto_const_nhds.mul ((tendsto_nat_pow_div_succ_pow_zero (a := s - l) (b := s)
              (by have := Finset.mem_range.mp hl; omega)).mul hshift)
        simpa [Finset.sum_ite_eq'] using hlim
  · rw [integral_gaussianReal_std_odd]
    simp_rw [show ∀ K : ℕ, boolAvg (K + 1) (fun y => ((Real.sqrt ((K : ℝ) + 1))⁻¹ * radSum (K + 1) y) ^ (2 * s + 1)) = 0 from fun K => by
      simp_rw [mul_pow]; rw [boolAvg_mul_const, boolAvg_radSum_odd, mul_zero]]
    exact tendsto_const_nhds

end

end EverythingIsALie.Bridge.Phi42D
