/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeTorusNelsonWick

/-!
# Uniform-in-`δ` Lattice Torus Nelson Exponential Integrability

Combines the uniform-in-`δ` lattice variance bound (`latVar_le_log`), uniform-in-`δ` `L²` Wick
tail bound (`integral_latWickSmeared_sub_sq_le`), and Gaussian hypercontractivity
(`gff_hypercontractivity_modePoly`) to prove uniform-in-`δ` exponential integrability for the
lattice torus `φ⁴₂` interaction with arbitrary `L²`-bounded Wick-constant shifts:

1. **`IsModePoly` closure (`isModePoly_latWickSmeared`, `memLp_of_isModePoly`):** realizes every
   UV-cutoff smeared lattice Wick power `latWickSmeared L m N K n f` as a degree-`≤ n` polynomial
   in the finite mode set `latFreq2D N`.
2. **Shifted-Wick Uniform Lattice Nelson Estimate (`latTorus_nelson_shifted_uniform`):**
   for every `L > 0`, `m > 0`, `B ≥ 0`, `α ≥ 0`, `N ≥ 1`, `0 ≤ f ≤ 1`, and ANY shift `h` with
   `δ² ∑_x f(x) (h x)² ≤ B`,
   `∫ exp (-α * latWickActionShifted L m N f h φ) ∂latTorusGFFMeasure ≤ latNelsonBound L m B α`
   (completely independent of `N`).
3. **Half-Dirichlet Torus Exponential Integrability (`latTorus_nelson_uniform`):**
   specializes to `V_{δ,Ω}^{HD}(φ) = δ² ∑_{x ∈ Ω} :φ(x)⁴:_{c_δ + Δc}` for every `p ≥ 1`, `lam > 0`,
   bounded shift `|Δc| ≤ B_c`, `N ≥ 2`, and `Ω : Finset (Fin N × Fin N)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. `IsModePoly` Closure and `L^q` Membership -/

theorem isModePoly_const (S : Finset (ℤ × ℤ)) (d : ℕ) (a : ℝ) :
    IsModePoly S d (fun _ => a) :=
  ⟨{0}, fun _ => a, fun α hα => by rw [Finset.mem_singleton.mp hα]; simp, fun _ => by simp⟩

theorem isModePoly_add {S : Finset (ℤ × ℤ)} {d : ℕ} {F G : GFFSample → ℝ}
    (hF : IsModePoly S d F) (hG : IsModePoly S d G) : IsModePoly S d (fun ω => F ω + G ω) := by
  classical
  obtain ⟨I₁, c₁, hd₁, he₁⟩ := hF; obtain ⟨I₂, c₂, hd₂, he₂⟩ := hG
  refine ⟨I₁ ∪ I₂, fun α => (if α ∈ I₁ then c₁ α else 0) + (if α ∈ I₂ then c₂ α else 0),
    fun α hα => (Finset.mem_union.mp hα).elim (hd₁ α) (hd₂ α), fun ω => ?_⟩
  dsimp only; rw [he₁, he₂]
  have h1 : ∑ α ∈ I₁ ∪ I₂, (if α ∈ I₁ then c₁ α else 0) * ∏ k : S, (ω k.1) ^ (α k) =
      ∑ α ∈ I₁, c₁ α * ∏ k : S, (ω k.1) ^ (α k) := by
    rw [← Finset.sum_subset Finset.subset_union_left (fun _ _ h => by simp [h])]
    exact Finset.sum_congr rfl fun _ h => by simp [h]
  have h2 : ∑ α ∈ I₁ ∪ I₂, (if α ∈ I₂ then c₂ α else 0) * ∏ k : S, (ω k.1) ^ (α k) =
      ∑ α ∈ I₂, c₂ α * ∏ k : S, (ω k.1) ^ (α k) := by
    rw [← Finset.sum_subset Finset.subset_union_right (fun _ _ h => by simp [h])]
    exact Finset.sum_congr rfl fun _ h => by simp [h]
  rw [← h1, ← h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem isModePoly_smul {S : Finset (ℤ × ℤ)} {d : ℕ} (a : ℝ) {F : GFFSample → ℝ}
    (hF : IsModePoly S d F) : IsModePoly S d (fun ω => a * F ω) := by
  obtain ⟨I, c, hd, he⟩ := hF
  exact ⟨I, fun α => a * c α, hd, fun ω => by dsimp only; rw [he, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring⟩

theorem isModePoly_sub {S : Finset (ℤ × ℤ)} {d : ℕ} {F G : GFFSample → ℝ}
    (hF : IsModePoly S d F) (hG : IsModePoly S d G) : IsModePoly S d (fun ω => F ω - G ω) := by
  have h := isModePoly_add hF (isModePoly_smul (-1) hG)
  simpa only [sub_eq_add_neg, neg_one_mul] using h

theorem isModePoly_mono {S : Finset (ℤ × ℤ)} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {F : GFFSample → ℝ}
    (hF : IsModePoly S d₁ F) : IsModePoly S d₂ F := by
  obtain ⟨I, c, hdeg, he⟩ := hF; exact ⟨I, c, fun α hα => (hdeg α hα).trans hd, he⟩

theorem isModePoly_sum {ι : Type*} (s : Finset ι) (S : Finset (ℤ × ℤ)) (d : ℕ)
    (F : ι → GFFSample → ℝ) (hF : ∀ i ∈ s, IsModePoly S d (F i)) :
    IsModePoly S d (fun ω => ∑ i ∈ s, F i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isModePoly_const S d 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact isModePoly_add (hF a (Finset.mem_insert_self a s)) (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

theorem isModePoly_mul {S : Finset (ℤ × ℤ)} {d₁ d₂ : ℕ} {F G : GFFSample → ℝ}
    (hF : IsModePoly S d₁ F) (hG : IsModePoly S d₂ G) : IsModePoly S (d₁ + d₂) (fun ω => F ω * G ω) := by
  classical
  obtain ⟨I₁, c₁, hd₁, he₁⟩ := hF; obtain ⟨I₂, c₂, hd₂, he₂⟩ := hG
  rw [show (fun ω => F ω * G ω) = fun ω => ∑ α₁ ∈ I₁, ∑ α₂ ∈ I₂,
      (c₁ α₁ * c₂ α₂) * ∏ k : S, (ω k.1) ^ (α₁ k + α₂ k) from funext fun ω => by
    rw [he₁, he₂, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp_rw [pow_add, Finset.prod_mul_distrib]; ring]
  refine isModePoly_sum I₁ S (d₁ + d₂) _ fun α₁ hα₁ => isModePoly_sum I₂ S (d₁ + d₂) _ fun α₂ hα₂ =>
    ⟨{α₁ + α₂}, fun _ => c₁ α₁ * c₂ α₂, fun α hα => ?_, fun _ => by simp⟩
  rw [Finset.mem_singleton.mp hα]; simp only [Pi.add_apply, Finset.sum_add_distrib]
  exact add_le_add (hd₁ α₁ hα₁) (hd₂ α₂ hα₂)

theorem memLp_of_isModePoly {S : Finset (ℤ × ℤ)} {d : ℕ} {F : GFFSample → ℝ}
    (hF : IsModePoly S d F) (q : ℝ≥0∞) (hq : q ≠ ∞) : MemLp F q (gffMeasure 1 zero_lt_one) := by
  obtain ⟨I, c, _, he⟩ := hF
  rw [show F = fun ω => ∑ α ∈ I, c α * ∏ j : S, (ω j.1) ^ (α j) from funext he]
  refine (memLp_finsetSum' (f := fun α (ω : GFFSample) => c α * ∏ j : S, (ω j.1) ^ (α j)) I
    fun α _ => ?_).ae_eq (Eventually.of_forall fun ω => by simp [Finset.sum_apply])
  have hprod : ∀ s : Finset S, ∀ r : ℝ≥0∞, r ≠ ∞ →
      MemLp (fun ω => ∏ j ∈ s, (ω j.1) ^ (α j)) r (gffMeasure 1 zero_lt_one) := fun s => by
    induction s using Finset.induction_on with
    | empty => intro r _; simpa using memLp_const (1 : ℝ)
    | insert a s ha ih =>
      intro r hr; simp_rw [Finset.prod_insert ha]
      exact memLp_mul_of_all (fun r' hr' => memLp_pow_of_memLp_all (memLp_gff_eval 1 zero_lt_one a.1) (α a) r' hr')
        (fun r' hr' => ih r' hr') r hr
  exact (hprod Finset.univ q hq).const_mul (c α)

private lemma isModePoly_latFieldCutoff (L m : ℝ) (N K : ℕ) (x : Fin N × Fin N) :
    IsModePoly (latFreq2D N) 1 (fun ω => latFieldCutoff L m N K ω x) := by
  classical
  unfold latFieldCutoff
  refine isModePoly_sum (latCutoffModes N K) (latFreq2D N) 1 _ fun k hk => ?_
  let k' : latFreq2D N := ⟨k, (Finset.mem_inter.mp hk).1⟩
  let δ : latFreq2D N → ℕ := fun j => if j = k' then 1 else 0
  refine ⟨{δ}, fun _ => latModeCoeff L m N k * latBasis N k x,
    fun α hα => by rw [Finset.mem_singleton.mp hα]; simp [δ], fun ω => ?_⟩
  simp only [Finset.sum_singleton, δ]
  rw [show (∏ j : latFreq2D N, (ω j.1) ^ (if j = k' then 1 else 0)) = ω k by
    rw [Finset.prod_eq_single k' (fun j _ hj => by simp [hj]) (by simp)]; simp [k']]

/-- Every UV-cutoff smeared lattice Wick power is a degree-`≤ n` polynomial in `latFreq2D N`. -/
theorem isModePoly_latWickSmeared (L m : ℝ) (N K n : ℕ) (f : Fin N × Fin N → ℝ) :
    IsModePoly (latFreq2D N) n (latWickSmeared L m N K n f) := by
  have hpt : ∀ x, IsModePoly (latFreq2D N) n (fun ω => wickPoly n (latVar L m N K) (latFieldCutoff L m N K ω x)) := fun x => by
    induction n using Nat.strong_induction_on with
    | h r ih => match r with
      | 0 => simpa [wickPoly] using isModePoly_const (latFreq2D N) 0 1
      | 1 => simpa [wickPoly] using isModePoly_latFieldCutoff L m N K x
      | s + 2 =>
        have h1 := isModePoly_mono (by omega : 1 + (s + 1) ≤ s + 2)
          (isModePoly_mul (isModePoly_latFieldCutoff L m N K x) (ih (s + 1) (by omega)))
        have h2 := isModePoly_mono (by omega : s ≤ s + 2)
          (isModePoly_smul (-(((s + 1 : ℕ) : ℝ) * latVar L m N K)) (ih s (by omega)))
        simpa [wickPoly, sub_eq_add_neg, neg_mul] using isModePoly_add h1 h2
  unfold latWickSmeared
  exact isModePoly_smul _ (isModePoly_sum Finset.univ _ n _ fun x _ => by
    simpa [mul_comm] using isModePoly_smul (f x) (hpt x))

/-! ### 2. Shifted-Wick Interaction and Uniform-in-`δ` Lattice Torus Nelson Estimate -/

/-- Exact algebraic shift identity for fourth-order Wick polynomials. -/
theorem wickPoly_four_shift (v h t : ℝ) :
    wickPoly 4 (v + h) t = wickPoly 4 v t - 6 * h * wickPoly 2 v t + 3 * h ^ 2 := by
  rw [wickPoly_four, wickPoly_four, wickPoly_two]; ring

/-- Shifted lattice quartic Wick interaction `δ² ∑_x f(x) W_4(c_δ + h(x), φ(x))`. -/
def latWickActionShifted (L m : ℝ) (N : ℕ) (f h : Fin N × Fin N → ℝ)
    (φ : Fin N × Fin N → ℝ) : ℝ :=
  (latSpacing L N) ^ 2 * ∑ x : Fin N × Fin N, f x * wickPoly 4 (latFullVar L m N + h x) (φ x)

/-- Lattice Half-Dirichlet quartic interaction on `Ω ⊆ (Fin N)²` with Wick constant `c_δ + Δc`. -/
def latWickActionHD (L m : ℝ) (N : ℕ) (Δc : ℝ) (Ω : Finset (Fin N × Fin N))
    (φ : Fin N × Fin N → ℝ) : ℝ :=
  (latSpacing L N) ^ 2 * ∑ x ∈ Ω, wickPoly 4 (latFullVar L m N + Δc) (φ x)

/-- `N`-independent logarithmic lower-bound constant in the lattice Nelson estimate. -/
def latNelsonLogConst (L m B : ℝ) : ℝ :=
  12 * L ^ 2 * (latVarLogConst L m) ^ 2 + 12 * B

/-- `N`-independent hypercontractivity tail constant in the lattice Nelson estimate. -/
def latNelsonTailConst (L m B : ℝ) : ℝ :=
  max (2 * L ^ 4 * latWickConvConst L m 4 + 72 * L ^ 2 * B * latWickConvConst L m 2) 1

/-- Explicit `N`-independent uniform upper bound on `∫ exp (-α V_{δ,f,h}) ∂μ_{δ,L}`. -/
def latNelsonBound (L m B α : ℝ) : ℝ :=
  nelsonExpBound (latNelsonLogConst L m B) (latNelsonTailConst L m B) α

theorem latNelsonLogConst_pos {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B) :
    0 < latNelsonLogConst L m B := by
  unfold latNelsonLogConst; have := latVarLogConst_pos hL hm; positivity

/-- **Uniform-in-`δ` Lattice Torus Nelson Estimate (with arbitrary `L²`-bounded Wick shift `h`):**
for EVERY `L > 0`, `m > 0`, `B ≥ 0`, `α ≥ 0`, `N ≥ 1`, `0 ≤ f ≤ 1`, and ANY shift `h` satisfying
`δ² ∑_x f(x) (h x)² ≤ B`, `exp (-α * latWickActionShifted L m N f h)` is integrable under
`latTorusGFFMeasure L hL m hm N` with integral bounded by `latNelsonBound L m B α` (independent of `N`). -/
theorem latTorus_nelson_shifted_uniform {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {B α : ℝ} (hB : 0 ≤ B) (hα : 0 ≤ α) {N : ℕ} (hN : 1 ≤ N)
    {f h : Fin N × Fin N → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hh_L2 : (latSpacing L N) ^ 2 * ∑ x : Fin N × Fin N, f x * (h x) ^ 2 ≤ B) :
    Integrable (fun φ => Real.exp (-α * latWickActionShifted L m N f h φ)) (latTorusGFFMeasure L hL m hm N) ∧
      ∫ φ, Real.exp (-α * latWickActionShifted L m N f h φ) ∂latTorusGFFMeasure L hL m hm N ≤
        latNelsonBound L m B α := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let X : GFFSample → ℝ := fun ω => latWickActionShifted L m N f h (latTorusField L m N ω)
  have hX_meas : Measurable X :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun x _ =>
      measurable_const.mul ((continuous_wickPoly 4 _).measurable.comp
        ((measurable_pi_apply x).comp (measurable_latTorusField L m N))))
  have hmain : Integrable (fun ω => Real.exp (-α * X ω)) (gffMeasure 1 zero_lt_one) ∧
      ∫ ω, Real.exp (-α * X ω) ∂gffMeasure 1 zero_lt_one ≤ latNelsonBound L m B α := by
    refine nelson_exp_integrable_abstract 1 zero_lt_one (latNelsonLogConst_pos hL hm hB) (le_max_right _ _) hX_meas (fun K => ?_) hα
    let K' : ℕ := min K N
    let Y : GFFSample → ℝ := fun ω =>
      (latSpacing L N) ^ 2 * ∑ x : Fin N × Fin N, f x * wickPoly 4 (latVar L m N K' + h x) (latFieldCutoff L m N K' ω x)
    refine ⟨Y, fun ω => ?_, fun p hp => ?_⟩
    · have hlog_nn : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K])
      have hlog_mono : 1 + Real.log ((K' : ℝ) + 1) ≤ 1 + Real.log ((K : ℝ) + 1) := by
        linarith [Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right (min_le_left K N) 1 : (K' : ℝ) + 1 ≤ (K : ℝ) + 1)]
      have hvK : latVar L m N K' ≤ latVarLogConst L m * (1 + Real.log ((K : ℝ) + 1)) :=
        (latVar_le_log hL hm hN K').trans (mul_le_mul_of_nonneg_left hlog_mono (latVarLogConst_pos hL hm).le)
      have hvK_sq : (latVar L m N K') ^ 2 ≤ (latVarLogConst L m) ^ 2 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (latVar_nonneg hL hm N K') hvK 2
      have hpt : ∀ x, -12 * (latVar L m N K') ^ 2 * f x - 12 * (f x * (h x) ^ 2) ≤
          f x * wickPoly 4 (latVar L m N K' + h x) (latFieldCutoff L m N K' ω x) := fun x => by
        have h1 := wickPoly_four_ge (latVar L m N K' + h x) (latFieldCutoff L m N K' ω x)
        have h2 : (latVar L m N K' + h x) ^ 2 ≤ 2 * (latVar L m N K') ^ 2 + 2 * (h x) ^ 2 := by
          nlinarith [sq_nonneg (latVar L m N K' - h x)]
        nlinarith [hf0 x]
      have hsum_f : (latSpacing L N) ^ 2 * ∑ x : Fin N × Fin N, f x ≤ L ^ 2 := by
        have hle : ∑ x : Fin N × Fin N, f x ≤ (N : ℝ) ^ 2 :=
          (Finset.sum_le_sum fun x _ => hf1 x).trans_eq (by simp [Fintype.card_prod, Fintype.card_fin, sq])
        exact (mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans_eq (by unfold latSpacing; field_simp [hNpos.ne'])
      have hY_lb : -12 * L ^ 2 * (latVar L m N K') ^ 2 - 12 * B ≤ Y ω := by
        have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun x _ => hpt x) (sq_nonneg (latSpacing L N))
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_sub] at hs
        dsimp only [Y]; nlinarith [sq_nonneg (latVar L m N K')]
      have h1log : 1 ≤ (1 + Real.log ((K : ℝ) + 1)) ^ 2 := one_le_pow₀ (by linarith)
      unfold latNelsonLogConst; nlinarith [hB, sq_nonneg L]
    · have hdiff_eq : (fun ω => X ω - Y ω) = fun ω =>
          (latWickSmeared L m N N 4 f ω - latWickSmeared L m N K' 4 f ω) +
            (-6) * (latWickSmeared L m N N 2 (fun x => f x * h x) ω -
              latWickSmeared L m N K' 2 (fun x => f x * h x) ω) := funext fun ω => by
        dsimp only [X, Y, latWickActionShifted, latWickSmeared, latTorusField, latFullVar]
        simp_rw [wickPoly_four_shift]
        rw [← mul_sub, ← mul_sub, ← mul_sub, ← mul_assoc, mul_comm (-6), mul_assoc, ← mul_add]
        congr 1
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hp4 := isModePoly_sub (isModePoly_latWickSmeared L m N N 4 f) (isModePoly_latWickSmeared L m N K' 4 f)
      have hp2 := isModePoly_sub (isModePoly_latWickSmeared L m N N 2 (fun x => f x * h x))
        (isModePoly_latWickSmeared L m N K' 2 (fun x => f x * h x))
      have hpoly : IsModePoly (latFreq2D N) 4 (fun ω => X ω - Y ω) := by
        rw [hdiff_eq]; exact isModePoly_add hp4 (isModePoly_smul (-6) (isModePoly_mono (by omega : 2 ≤ 4) hp2))
      refine ⟨memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_of_isModePoly hpoly) (2 * p) 1 (by simp)), ?_⟩
      have hhc := gff_hypercontractivity_modePoly 1 zero_lt_one (latFreq2D N) 4 p hp hpoly
      have hL2 : ∫ ω, (X ω - Y ω) ^ 2 ∂gffMeasure 1 zero_lt_one ≤ latNelsonTailConst L m B * ((K : ℝ) + 1)⁻¹ := by
        by_cases hKN : K ≤ N
        · have hK' : K' = K := min_eq_left hKN
          have hI4 := (memLp_of_isModePoly hp4 2 (by simp)).integrable_sq
          have hI2 := (memLp_of_isModePoly hp2 2 (by simp)).integrable_sq
          have hIXY := (memLp_of_isModePoly hpoly 2 (by simp)).integrable_sq
          have hpt2 : ∀ ω, (X ω - Y ω) ^ 2 ≤
              2 * (latWickSmeared L m N N 4 f ω - latWickSmeared L m N K' 4 f ω) ^ 2 +
              72 * (latWickSmeared L m N N 2 (fun x => f x * h x) ω - latWickSmeared L m N K' 2 (fun x => f x * h x) ω) ^ 2 := fun ω => by
            rw [congrFun hdiff_eq ω]
            nlinarith [sq_nonneg ((latWickSmeared L m N N 4 f ω - latWickSmeared L m N K' 4 f ω) +
              6 * (latWickSmeared L m N N 2 (fun x => f x * h x) ω - latWickSmeared L m N K' 2 (fun x => f x * h x) ω))]
          have hmono := integral_mono hIXY ((hI4.const_mul 2).add (hI2.const_mul 72)) hpt2
          simp only [Pi.add_apply] at hmono
          rw [integral_add (hI4.const_mul 2) (hI2.const_mul 72), integral_const_mul, integral_const_mul] at hmono
          have h4 := integral_latWickSmeared_sub_sq_le hL hm hN (show K' ≤ N from min_le_right K N) (by omega : 1 ≤ 4) f
          have h2 := integral_latWickSmeared_sub_sq_le hL hm hN (show K' ≤ N from min_le_right K N) (by omega : 1 ≤ 2) (fun x => f x * h x)
          rw [hK'] at h4 h2
          have hf2_le : ((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x) ^ 2 ≤ 1 := by
            have hs : ∑ x : Fin N × Fin N, (f x) ^ 2 ≤ (N : ℝ) ^ 2 :=
              (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun x _ => by nlinarith [hf0 x, hf1 x]).trans_eq
                (by simp [Fintype.card_prod, Fintype.card_fin, sq])
            exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (inv_mul_cancel₀ (pow_ne_zero 2 hNpos.ne'))
          have hfh2_le : L ^ 2 * (((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x * h x) ^ 2) ≤ B := by
            have hs : ∑ x : Fin N × Fin N, (f x * h x) ^ 2 ≤ ∑ x : Fin N × Fin N, f x * (h x) ^ 2 :=
              Finset.sum_le_sum fun x _ => by
                rw [mul_pow]
                exact mul_le_mul_of_nonneg_right (by nlinarith [hf0 x, hf1 x]) (sq_nonneg (h x))
            have hsc : (latSpacing L N) ^ 2 = L ^ 2 * ((N : ℝ) ^ 2)⁻¹ := by unfold latSpacing; rw [div_pow, div_eq_mul_inv]
            rw [← mul_assoc, ← hsc]; exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans hh_L2
          have h4' : ∫ ω, (latWickSmeared L m N N 4 f ω - latWickSmeared L m N K' 4 f ω) ^ 2 ∂gffMeasure 1 zero_lt_one ≤
              L ^ 4 * latWickConvConst L m 4 * ((K : ℝ) + 1)⁻¹ := by
            rw [hK']; exact h4.trans (mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right (mul_nonneg (by positivity) (latWickConvConst_nonneg hL hm 4)) hf2_le) (by positivity))
          have h2' : ∫ ω, (latWickSmeared L m N N 2 (fun x => f x * h x) ω - latWickSmeared L m N K' 2 (fun x => f x * h x) ω) ^ 2 ∂gffMeasure 1 zero_lt_one ≤
              L ^ 2 * B * latWickConvConst L m 2 * ((K : ℝ) + 1)⁻¹ := by
            rw [hK']; refine h2.trans ?_
            have hrew : L ^ 4 * latWickConvConst L m 2 * (((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x * h x) ^ 2) =
                L ^ 2 * latWickConvConst L m 2 * (L ^ 2 * (((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (f x * h x) ^ 2)) := by ring
            rw [hrew]; exact mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left hfh2_le (mul_nonneg (sq_nonneg L) (latWickConvConst_nonneg hL hm 2))).trans_eq (by ring)) (by positivity)
          have hle_max : 2 * L ^ 4 * latWickConvConst L m 4 + 72 * L ^ 2 * B * latWickConvConst L m 2 ≤ latNelsonTailConst L m B :=
            le_max_left _ _
          calc ∫ ω, (X ω - Y ω) ^ 2 ∂gffMeasure 1 zero_lt_one
              ≤ 2 * (L ^ 4 * latWickConvConst L m 4 * ((K : ℝ) + 1)⁻¹) +
                72 * (L ^ 2 * B * latWickConvConst L m 2 * ((K : ℝ) + 1)⁻¹) := by linarith
            _ = (2 * L ^ 4 * latWickConvConst L m 4 + 72 * L ^ 2 * B * latWickConvConst L m 2) * ((K : ℝ) + 1)⁻¹ := by ring
            _ ≤ latNelsonTailConst L m B * ((K : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_right hle_max (by positivity)
        · have hK' : K' = N := min_eq_right (le_of_not_ge hKN)
          have h0 : (fun ω => (X ω - Y ω) ^ 2) = fun _ => 0 := funext fun ω => by
            simp [X, Y, latWickActionShifted, latTorusField, latFullVar, hK']
          rw [h0, integral_zero]
          exact mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (by positivity)
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have h2p1 : (0 : ℝ) ≤ (2 * (p : ℝ) - 1) ^ 4 := pow_nonneg (by linarith) 4
      exact hhc.trans (pow_le_pow_left₀ (mul_nonneg h2p1 (integral_nonneg fun _ => sq_nonneg _))
        (mul_le_mul_of_nonneg_left hL2 h2p1) p)
  have hmeas_F : Measurable (fun φ : Fin N × Fin N → ℝ => Real.exp (-α * latWickActionShifted L m N f h φ)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun x _ => measurable_const.mul
        ((continuous_wickPoly 4 _).measurable.comp (measurable_pi_apply x)))))
  have hint_map : Integrable (fun φ => Real.exp (-α * latWickActionShifted L m N f h φ)) (latTorusGFFMeasure L hL m hm N) :=
    (integrable_map_measure hmeas_F.aestronglyMeasurable (measurable_latTorusField L m N).aemeasurable).mpr hmain.1
  refine ⟨hint_map, ?_⟩
  rw [latTorusGFFMeasure, integral_map (measurable_latTorusField L m N).aemeasurable hmeas_F.aestronglyMeasurable]
  exact hmain.2

/-- **Uniform-in-`δ` Lattice Torus Exponential Integrability for `V_{δ,Ω}^{HD}` (with optional `O(1)` shift `Δc`):**
for every `L > 0`, `m > 0`, `p ≥ 1`, `lam > 0`, `|Δc| ≤ B_c`, `N ≥ 2`, and `Ω : Finset (Fin N × Fin N)`,
`∫ exp (-p * lam * V_{δ,Ω}^{HD}) ∂latTorusGFFMeasure ≤ latNelsonBound L m (L² * B_c²) (p * lam)`. -/
theorem latTorus_nelson_uniform {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {p lam B_c Δc : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam) (_hBc : 0 ≤ B_c) (hΔ : |Δc| ≤ B_c)
    {N : ℕ} (hN : 2 ≤ N) (Ω : Finset (Fin N × Fin N)) :
    Integrable (fun φ => Real.exp (-(p * lam) * latWickActionHD L m N Δc Ω φ)) (latTorusGFFMeasure L hL m hm N) ∧
      ∫ φ, Real.exp (-(p * lam) * latWickActionHD L m N Δc Ω φ) ∂latTorusGFFMeasure L hL m hm N ≤
        latNelsonBound L m (L ^ 2 * B_c ^ 2) (p * lam) := by
  classical
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let f : Fin N × Fin N → ℝ := fun x => if x ∈ Ω then 1 else 0
  have heq : ∀ φ, latWickActionHD L m N Δc Ω φ = latWickActionShifted L m N f (fun _ => Δc) φ := fun φ => by
    unfold latWickActionHD latWickActionShifted; congr 1
    rw [← Finset.sum_subset (Finset.subset_univ Ω) fun x _ hx => by simp [f, hx]]
    exact Finset.sum_congr rfl fun x hx => by simp [f, hx]
  have hh_L2 : (latSpacing L N) ^ 2 * ∑ x : Fin N × Fin N, f x * Δc ^ 2 ≤ L ^ 2 * B_c ^ 2 := by
    have hΔsq : Δc ^ 2 ≤ B_c ^ 2 := by rw [← sq_abs Δc]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
    have h1 : ∑ x : Fin N × Fin N, f x * Δc ^ 2 ≤ (N : ℝ) ^ 2 * B_c ^ 2 :=
      (Finset.sum_le_sum fun x _ => by
        dsimp only [f]; split_ifs
        · simpa using hΔsq
        · simp [sq_nonneg B_c]).trans_eq (by simp [Fintype.card_prod, Fintype.card_fin, sq])
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (by unfold latSpacing; field_simp [hNpos.ne'])
  simpa only [heq] using latTorus_nelson_shifted_uniform hL hm (by positivity) (by positivity : 0 ≤ p * lam) hN1
    (fun x => by dsimp only [f]; split_ifs <;> norm_num) (fun x => by dsimp only [f]; split_ifs <;> norm_num) hh_L2

end

end SymmetryPhysics.QFT2D.Phi42D
