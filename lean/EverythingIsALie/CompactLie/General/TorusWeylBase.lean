/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Shared All-Rank Maximal-Torus Integration and Weyl Alternator Orthogonality Engine
Provides the shared `r`-dimensional iterated torus integral `torusIntegral` over `[0, 2π]^r`
(linearity, Fourier orthogonality, rank `2, 3, 4` unfolding) and the unified `CompactWeylData r`
engine (`torusChar`, `weylAlt`, `weylInner`, Klimyk–Brauer multiplication, orthogonality, Parseval).
-/
namespace EverythingIsALie.CompactLie
open scoped Matrix BigOperators
noncomputable section

private abbrev eI (k : ℤ) (θ : ℝ) : ℂ := Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)
private lemma star_eI (k : ℤ) (t : ℝ) : star (eI k t) = eI (-k) t := by unfold eI; rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
private lemma eI_mul (a b : ℤ) (t : ℝ) : eI a t * eI b t = eI (a + b) t := by unfold eI; rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma continuous_eI (k : ℤ) : Continuous (fun t : ℝ => eI k t) := Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
private lemma integral_eI (k : ℤ) : ∫ θ in (0 : ℝ)..(2 * Real.pi), eI k θ = if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0; · subst hk; simp [eI]
  · rw [if_neg hk]; let c : ℂ := (k : ℂ) * Complex.I; have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    rw [show (fun θ : ℝ => eI k θ) = (fun θ : ℝ => Complex.exp (c * (θ : ℂ))) from funext fun θ => by unfold eI; congr 1; simp only [c]; ring,
      integral_exp_mul_complex hc, show Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 by rw [show c * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by simp only [c]; push_cast; ring, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow],
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]
/-! ### 1. General `k`-Dimensional Iterated Torus `intervalIntegral` Engine -/
/-- Iterated `k`-dimensional `intervalIntegral` over `[0, 2π]^k` and parameter continuity. -/
def torusIntegral : (k : ℕ) → ((Fin k → ℝ) → ℂ) → ℂ
  | 0, f => f Fin.elim0 | k + 1, f => ∫ t in (0 : ℝ)..(2 * Real.pi), torusIntegral k (fun v => f (Fin.cons t v))
private lemma continuous_finCons (k : ℕ) : Continuous (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) :=
  continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
theorem continuous_torusIntegral {X : Type*} [TopologicalSpace X] :
    ∀ (k : ℕ) {F : X → (Fin k → ℝ) → ℂ}, Continuous (Function.uncurry F) → Continuous (fun x => torusIntegral k (F x))
  | 0, _, hF => hF.comp (continuous_id.prodMk continuous_const)
  | k + 1, F, hF => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_torusIntegral k (F := fun (p : X × ℝ) v => F p.1 (Fin.cons p.2 v)) <|
        hF.comp ((continuous_fst.comp continuous_fst).prodMk ((continuous_finCons k).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))) 0 (2 * Real.pi)

/-- Linearity of `torusIntegral` (zero, constant multiplication, addition, finite sums). -/
theorem torusIntegral_zero_fun : ∀ k : ℕ, torusIntegral k (fun _ => 0) = 0
  | 0 => rfl | k + 1 => by simp [torusIntegral, torusIntegral_zero_fun k]
theorem torusIntegral_const_mul : ∀ (k : ℕ) (c : ℂ) (f : (Fin k → ℝ) → ℂ), torusIntegral k (fun v => c * f v) = c * torusIntegral k f
  | 0, _, _ => rfl | k + 1, c, f => by simp only [torusIntegral, torusIntegral_const_mul k c]; exact intervalIntegral.integral_const_mul c _
theorem torusIntegral_add : ∀ (k : ℕ) {f g : (Fin k → ℝ) → ℂ}, Continuous f → Continuous g → torusIntegral k (fun v => f v + g v) = torusIntegral k f + torusIntegral k g
  | 0, _, _, _, _ => rfl | k + 1, f, g, hf, hg => by
    have hcons (t : ℝ) : Continuous (fun v : Fin k → ℝ => (Fin.cons t v : Fin (k + 1) → ℝ)) := (continuous_finCons k).comp (continuous_const.prodMk continuous_id)
    have hcf : Continuous (fun t : ℝ => torusIntegral k (fun v => f (Fin.cons t v))) := continuous_torusIntegral k (hf.comp (continuous_finCons k))
    have hcg : Continuous (fun t : ℝ => torusIntegral k (fun v => g (Fin.cons t v))) := continuous_torusIntegral k (hg.comp (continuous_finCons k))
    simp only [torusIntegral]; rw [show (fun t : ℝ => torusIntegral k (fun v => f (Fin.cons t v) + g (Fin.cons t v))) = (fun t : ℝ => torusIntegral k (fun v => f (Fin.cons t v)) + torusIntegral k (fun v => g (Fin.cons t v))) from funext fun t => torusIntegral_add k (hf.comp (hcons t)) (hg.comp (hcons t))]
    exact intervalIntegral.integral_add (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _)
theorem torusIntegral_finsetSum (k : ℕ) {ι : Type*} (s : Finset ι) {f : ι → (Fin k → ℝ) → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    torusIntegral k (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, torusIntegral k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [torusIntegral_zero_fun]
  | insert a t ha ih => have hft : ∀ i ∈ t, Continuous (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi); simp_rw [Finset.sum_insert ha]; rw [torusIntegral_add k (hf a (Finset.mem_insert_self a t)) (continuous_finsetSum t hft), ih hft]
/-- **`k`-Dimensional Fourier Orthogonality Theorem** on `[0, 2π]^k` and rank `2, 3, 4` unfolding. -/
theorem torusIntegral_fourier : ∀ (k : ℕ) (m : Fin k → ℤ),
    torusIntegral k (fun θ => ∏ i : Fin k, Complex.exp ((m i : ℂ) * (θ i : ℂ) * Complex.I)) = if m = 0 then (2 * Real.pi : ℂ) ^ k else 0
  | 0, m => by simp [torusIntegral, Subsingleton.elim m 0]
  | k + 1, m => by
    let m' : Fin k → ℤ := fun i => m i.succ
    have hstep (t : ℝ) : torusIntegral k (fun v => ∏ i : Fin (k + 1), Complex.exp ((m i : ℂ) * ((Fin.cons t v : Fin (k + 1) → ℝ) i : ℂ) * Complex.I)) = eI (m 0) t * (if m' = 0 then (2 * Real.pi : ℂ) ^ k else 0) := by
      have hprod (v : Fin k → ℝ) : ∏ i : Fin (k + 1), Complex.exp ((m i : ℂ) * ((Fin.cons t v : Fin (k + 1) → ℝ) i : ℂ) * Complex.I) = eI (m 0) t * ∏ i : Fin k, Complex.exp ((m' i : ℂ) * (v i : ℂ) * Complex.I) := by rw [Fin.prod_univ_succ]; simp [eI, m']
      simp_rw [hprod]; rw [torusIntegral_const_mul, torusIntegral_fourier k m']
    simp only [torusIntegral, hstep, intervalIntegral.integral_mul_const, integral_eI]
    by_cases hm : m = 0
    · subst hm; have hm' : m' = 0 := rfl; simp [hm', pow_succ']
    · rw [if_neg hm]; by_cases h0 : m 0 = 0
      · have hm' : m' ≠ 0 := fun h => hm (funext fun i => Fin.cases h0 (fun j => congrFun h j) i); simp [hm']
      · simp [h0]
theorem torusIntegral_two (f : (Fin 2 → ℝ) → ℂ) : torusIntegral 2 f = ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), f ![θ₁, θ₂] := rfl
theorem torusIntegral_three (f : (Fin 3 → ℝ) → ℂ) : torusIntegral 3 f = ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₃ in (0 : ℝ)..(2 * Real.pi), f ![θ₁, θ₂, θ₃] := rfl
theorem torusIntegral_four (f : (Fin 4 → ℝ) → ℂ) : torusIntegral 4 f = ∫ θ₀ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₃ in (0 : ℝ)..(2 * Real.pi), f ![θ₀, θ₁, θ₂, θ₃] := rfl

/-! ### 2. All-Rank Torus Character Orthogonality Engine with Weyl Density `|Δ|² / |W|` -/
/-- Axiomatic data for a finite Weyl group of rank `r` acting linearly on `ℤ^r` with sign `sign : W →* ℤˣ` and simple coroots. -/
structure CompactWeylData (r : ℕ) where
  W : Type
  [group : Group W]
  [fintype : Fintype W]
  [decEq : DecidableEq W]
  action : MulAction W (Fin r → ℤ)
  smul_add : ∀ (w : W) (x y : Fin r → ℤ), action.smul w (x + y) = action.smul w x + action.smul w y
  sign : W →* ℤˣ
  simpleCoroots : Fin r → (Fin r → ℤ)
  chamber_disjoint : ∀ s₁ s₂ : Fin r → ℤ, (∀ i : Fin r, 0 < simpleCoroots i ⬝ᵥ s₁) → (∀ i : Fin r, 0 < simpleCoroots i ⬝ᵥ s₂) → ∀ w : W, action.smul w s₁ = s₂ → s₁ = s₂ ∧ w = 1
attribute [instance] CompactWeylData.group CompactWeylData.fintype CompactWeylData.decEq
instance {r : ℕ} (D : CompactWeylData r) : MulAction D.W (Fin r → ℤ) := D.action

/-- Strict fundamental chamber, torus character `e^{i (m · θ)}`, and Weyl alternator `A_s`. -/
def CompactWeylData.IsStrictDom {r : ℕ} (D : CompactWeylData r) (s : Fin r → ℤ) : Prop := ∀ i : Fin r, 0 < D.simpleCoroots i ⬝ᵥ s
def torusChar (r : ℕ) (m : Fin r → ℤ) (θ : Fin r → ℝ) : ℂ := ∏ i : Fin r, Complex.exp ((m i : ℂ) * (θ i : ℂ) * Complex.I)
def weylAlt {r : ℕ} (D : CompactWeylData r) (s : Fin r → ℤ) (θ : Fin r → ℝ) : ℂ := ∑ w : D.W, ((D.sign w : ℤ) : ℂ) * torusChar r (w • s) θ
lemma torusChar_zero_angle (r : ℕ) (m : Fin r → ℤ) : torusChar r m 0 = 1 := by simp [torusChar]
lemma torusChar_add (r : ℕ) (a b : Fin r → ℤ) (θ : Fin r → ℝ) : torusChar r a θ * torusChar r b θ = torusChar r (a + b) θ := by
  unfold torusChar; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by simpa [eI] using eI_mul (a i) (b i) (θ i)
lemma star_torusChar (r : ℕ) (m : Fin r → ℤ) (θ : Fin r → ℝ) : star (torusChar r m θ) = torusChar r (-m) θ := by
  unfold torusChar; rw [star_prod]; exact Finset.prod_congr rfl fun i _ => by simpa [eI] using star_eI (m i) (θ i)
lemma continuous_torusChar (r : ℕ) (m : Fin r → ℤ) : Continuous (torusChar r m) := continuous_finsetProd _ fun i _ => (continuous_eI (m i)).comp (continuous_apply i)
lemma continuous_weylAlt {r : ℕ} (D : CompactWeylData r) (s : Fin r → ℤ) : Continuous (weylAlt D s) := continuous_finsetSum _ fun w _ => continuous_const.mul (continuous_torusChar r (w • s))
private lemma units_int_sq_cast (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Equivariance `A_{w • s} = ε(w) A_s`, wall vanishing, and universal Klimyk–Brauer multiplication. -/
theorem weylAlt_smul {r : ℕ} (D : CompactWeylData r) (w₀ : D.W) (s : Fin r → ℤ) (θ : Fin r → ℝ) : weylAlt D (w₀ • s) θ = ((D.sign w₀ : ℤ) : ℂ) * weylAlt D s θ := by
  unfold weylAlt; rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.mulRight w₀) _ _ fun w => ?_; simp only [Equiv.coe_mulRight, map_mul, Units.val_mul, Int.cast_mul, mul_smul]
  calc ((D.sign w : ℤ) : ℂ) * torusChar r (w • w₀ • s) θ = ((D.sign w : ℤ) : ℂ) * (((D.sign w₀ : ℤ) : ℂ) * ((D.sign w₀ : ℤ) : ℂ)) * torusChar r (w • w₀ • s) θ := by rw [units_int_sq_cast, mul_one]
    _ = ((D.sign w₀ : ℤ) : ℂ) * (((D.sign w : ℤ) : ℂ) * ((D.sign w₀ : ℤ) : ℂ) * torusChar r (w • w₀ • s) θ) := by ring
theorem weylAlt_eq_zero_of_odd_fix {r : ℕ} (D : CompactWeylData r) {w : D.W} {s : Fin r → ℤ} (hfix : w • s = s) (hodd : D.sign w = -1) (θ : Fin r → ℝ) : weylAlt D s θ = 0 := by
  have h := weylAlt_smul D w s θ; rw [hfix, hodd] at h; simp at h; linear_combination h / 2
theorem weylAlt_mul_invariant_char {r : ℕ} (D : CompactWeylData r) (s : Fin r → ℤ) (S : Finset (Fin r → ℤ)) (m : (Fin r → ℤ) → ℂ)
    (hS : ∀ (w : D.W), ∀ μ ∈ S, w • μ ∈ S) (hm : ∀ (w : D.W), ∀ μ ∈ S, m (w • μ) = m μ) (θ : Fin r → ℝ) :
    weylAlt D s θ * (∑ μ ∈ S, m μ * torusChar r μ θ) = ∑ μ ∈ S, m μ * weylAlt D (s + μ) θ := by
  unfold weylAlt; rw [Finset.sum_mul]
  have hstep (w : D.W) : ((D.sign w : ℤ) : ℂ) * torusChar r (w • s) θ * (∑ μ ∈ S, m μ * torusChar r μ θ) = ∑ ν ∈ S, m ν * (((D.sign w : ℤ) : ℂ) * torusChar r (w • (s + ν)) θ) := by
    have hbij : ∑ μ ∈ S, m μ * torusChar r μ θ = ∑ ν ∈ S, m ν * torusChar r (w • ν) θ := (Finset.sum_bij (fun ν _ => w • ν) (fun ν hν => hS w ν hν) (fun _ _ _ _ h => by simpa [inv_smul_smul] using congrArg (w⁻¹ • ·) h) (fun μ hμ => ⟨w⁻¹ • μ, hS w⁻¹ μ hμ, smul_inv_smul w μ⟩) (fun ν hν => by rw [hm w ν hν])).symm
    rw [hbij, Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by rw [show w • (s + ν) = w • s + w • ν from D.smul_add w s ν, ← torusChar_add]; ring
  simp_rw [hstep]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]

/-- **All-Rank Torus Alternator Orthogonality Theorem** and list-sum multiplicity extraction. -/
theorem compact_weylAlt_orthogonality {r : ℕ} (D : CompactWeylData r) {s₁ s₂ : Fin r → ℤ} (hs₁ : D.IsStrictDom s₁) (hs₂ : D.IsStrictDom s₂) :
    ((1 : ℂ) / ((Fintype.card D.W : ℂ) * (2 * Real.pi : ℂ) ^ r)) * torusIntegral r (fun θ => weylAlt D s₁ θ * star (weylAlt D s₂ θ)) = if s₁ = s₂ then 1 else 0 := by
  let term (w₁ w₂ : D.W) (θ : Fin r → ℝ) : ℂ := (((D.sign w₁ : ℤ) : ℂ) * ((D.sign w₂ : ℤ) : ℂ)) * torusChar r (w₁ • s₁ - w₂ • s₂) θ
  have hcont (w₁ w₂ : D.W) : Continuous (term w₁ w₂) := continuous_const.mul (continuous_torusChar r _)
  have hexpand (θ : Fin r → ℝ) : weylAlt D s₁ θ * star (weylAlt D s₂ θ) = ∑ w₁, ∑ w₂, term w₁ w₂ θ := by
    unfold weylAlt; rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun w₁ _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w₂ _ => ?_; simp only [star_mul, star_intCast, star_torusChar, term]
    rw [show (((D.sign w₁ : ℤ) : ℂ) * torusChar r (w₁ • s₁) θ) * (torusChar r (-(w₂ • s₂)) θ * ((D.sign w₂ : ℤ) : ℂ)) = (((D.sign w₁ : ℤ) : ℂ) * ((D.sign w₂ : ℤ) : ℂ)) * (torusChar r (w₁ • s₁) θ * torusChar r (-(w₂ • s₂)) θ) by ring, torusChar_add, sub_eq_add_neg]
  simp_rw [hexpand]; rw [torusIntegral_finsetSum r Finset.univ (f := fun w₁ θ => ∑ w₂, term w₁ w₂ θ) (fun w₁ _ => continuous_finsetSum _ fun w₂ _ => hcont w₁ w₂)]
  have hinner (w₁ : D.W) : torusIntegral r (fun θ => ∑ w₂ : D.W, term w₁ w₂ θ) = ∑ w₂ : D.W, if s₁ = s₂ ∧ w₁ = w₂ then (2 * Real.pi : ℂ) ^ r else 0 := by
    rw [torusIntegral_finsetSum r Finset.univ (f := fun w₂ θ => term w₁ w₂ θ) (fun w₂ _ => hcont w₁ w₂)]; refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [show term w₁ w₂ = fun θ => _ * torusChar r (w₁ • s₁ - w₂ • s₂) θ from rfl, torusIntegral_const_mul, show torusIntegral r (torusChar r (w₁ • s₁ - w₂ • s₂)) = if w₁ • s₁ - w₂ • s₂ = 0 then (2 * Real.pi : ℂ) ^ r else 0 from torusIntegral_fourier r _]
    by_cases hcond : s₁ = s₂ ∧ w₁ = w₂
    · obtain ⟨rfl, rfl⟩ := hcond; rw [sub_self, if_pos rfl, if_pos ⟨rfl, rfl⟩, units_int_sq_cast, one_mul]
    · have hne : w₁ • s₁ - w₂ • s₂ ≠ 0 := fun hz => by obtain ⟨hs, hw⟩ := D.chamber_disjoint s₁ s₂ hs₁ hs₂ (w₂⁻¹ * w₁) (by change (w₂⁻¹ * w₁) • s₁ = s₂; rw [mul_smul, sub_eq_zero.mp hz, inv_smul_smul]); exact hcond ⟨hs, (inv_mul_eq_one.mp hw).symm⟩
      rw [if_neg hcond, if_neg hne, mul_zero]
  simp_rw [hinner]; by_cases hs : s₁ = s₂
  · subst hs; have hdenom : ((Fintype.card D.W : ℂ) * (2 * Real.pi : ℂ) ^ r) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨1⟩))) (pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    simp only [true_and, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]; exact inv_mul_cancel₀ hdenom
  · simp [hs]
private lemma continuous_weylAlt_listSum {r : ℕ} (D : CompactWeylData r) : ∀ m : List (Fin r → ℤ), Continuous (fun θ => (m.map fun u => weylAlt D u θ).sum)
  | [] => continuous_const | u :: us => (continuous_weylAlt D u).add (continuous_weylAlt_listSum D us)
theorem compact_weylAlt_listSum_orthogonality {r : ℕ} (D : CompactWeylData r) (l : List (Fin r → ℤ)) {t : Fin r → ℤ} (hl : ∀ s ∈ l, D.IsStrictDom s) (ht : D.IsStrictDom t) :
    ((1 : ℂ) / ((Fintype.card D.W : ℂ) * (2 * Real.pi : ℂ) ^ r)) * torusIntegral r (fun θ => (l.map fun s => weylAlt D s θ).sum * star (weylAlt D t θ)) = (l.map fun s => if s = t then (1 : ℂ) else 0).sum := by
  induction l with | nil => simp [torusIntegral_zero_fun] | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    rw [torusIntegral_add r (f := fun θ => weylAlt D s θ * star (weylAlt D t θ)) (g := fun θ => (rest.map fun u => weylAlt D u θ).sum * star (weylAlt D t θ)) ((continuous_weylAlt D s).mul (continuous_star.comp (continuous_weylAlt D t))) ((continuous_weylAlt_listSum D rest).mul (continuous_star.comp (continuous_weylAlt D t))), mul_add, compact_weylAlt_orthogonality D (hl s (List.mem_cons_self ..)) ht, ih fun u hu => hl u (List.mem_cons_of_mem _ hu)]

/-- Normalized `r`-torus inner product with Weyl density `|Δ|² / |W|`, orthogonality, multiplicity extraction, and Parseval. -/
def weylInner {r : ℕ} (D : CompactWeylData r) (Δ f g : (Fin r → ℝ) → ℂ) : ℂ := ((1 : ℂ) / ((Fintype.card D.W : ℂ) * (2 * Real.pi : ℂ) ^ r)) * torusIntegral r (fun θ => f θ * star (g θ) * ((‖Δ θ‖ ^ 2 : ℝ) : ℂ))
private lemma norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
theorem compact_weylInner_orthogonality {r : ℕ} (D : CompactWeylData r) {Δ f g : (Fin r → ℝ) → ℂ} {s₁ s₂ : Fin r → ℤ}
    (hs₁ : D.IsStrictDom s₁) (hs₂ : D.IsStrictDom s₂) (hf : ∀ θ, Δ θ * f θ = weylAlt D s₁ θ) (hg : ∀ θ, Δ θ * g θ = weylAlt D s₂ θ) : weylInner D Δ f g = if s₁ = s₂ then 1 else 0 := by
  have heq : (fun θ => f θ * star (g θ) * ((‖Δ θ‖ ^ 2 : ℝ) : ℂ)) = (fun θ => weylAlt D s₁ θ * star (weylAlt D s₂ θ)) := funext fun θ => by rw [norm_sq_eq_mul_star, ← hf θ, ← hg θ, star_mul']; ring
  rw [weylInner, heq]; exact compact_weylAlt_orthogonality D hs₁ hs₂
theorem compact_weylInner_decomp_multiplicity {r : ℕ} {ι : Type*} (D : CompactWeylData r) (I : Finset ι) (c : ι → ℂ) (s : ι → (Fin r → ℤ)) {t : Fin r → ℤ} {Δ F g : (Fin r → ℝ) → ℂ}
    (hs : ∀ k ∈ I, D.IsStrictDom (s k)) (ht : D.IsStrictDom t) (hF : ∀ θ, Δ θ * F θ = ∑ k ∈ I, c k * weylAlt D (s k) θ) (hg : ∀ θ, Δ θ * g θ = weylAlt D t θ) : weylInner D Δ F g = ∑ k ∈ I, c k * (if s k = t then 1 else 0) := by
  have heq : (fun θ => F θ * star (g θ) * ((‖Δ θ‖ ^ 2 : ℝ) : ℂ)) = (fun θ => ∑ k ∈ I, c k * (weylAlt D (s k) θ * star (weylAlt D t θ))) := funext fun θ => by rw [norm_sq_eq_mul_star, show F θ * star (g θ) * (Δ θ * star (Δ θ)) = (Δ θ * F θ) * star (Δ θ * g θ) by rw [star_mul']; ring, hF θ, hg θ, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [weylInner, heq, torusIntegral_finsetSum r I (f := fun k θ => c k * (weylAlt D (s k) θ * star (weylAlt D t θ))) (fun k _ => continuous_const.mul ((continuous_weylAlt D (s k)).mul (continuous_star.comp (continuous_weylAlt D t)))), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk => by rw [torusIntegral_const_mul, ← mul_assoc, mul_comm ((1 : ℂ) / _), mul_assoc, compact_weylAlt_orthogonality D (hs k hk) ht]
theorem compact_weylInner_decomp_norm_sq {r : ℕ} {ι : Type*} (D : CompactWeylData r) (I : Finset ι) (c : ι → ℂ) (s : ι → (Fin r → ℤ)) {Δ F : (Fin r → ℝ) → ℂ}
    (hs : ∀ k ∈ I, D.IsStrictDom (s k)) (hinj : ∀ k₁ ∈ I, ∀ k₂ ∈ I, s k₁ = s k₂ → k₁ = k₂) (hF : ∀ θ, Δ θ * F θ = ∑ k ∈ I, c k * weylAlt D (s k) θ) : weylInner D Δ F F = ∑ k ∈ I, c k * star (c k) := by
  classical
  have heq : (fun θ => F θ * star (F θ) * ((‖Δ θ‖ ^ 2 : ℝ) : ℂ)) = (fun θ => ∑ k₁ ∈ I, ∑ k₂ ∈ I, (c k₁ * star (c k₂)) * (weylAlt D (s k₁) θ * star (weylAlt D (s k₂) θ))) := funext fun θ => by
    rw [norm_sq_eq_mul_star, show F θ * star (F θ) * (Δ θ * star (Δ θ)) = (Δ θ * F θ) * star (Δ θ * F θ) by rw [star_mul']; ring, hF θ, star_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k₁ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [star_mul']; ring
  rw [weylInner, heq, torusIntegral_finsetSum r I (f := fun k₁ θ => ∑ k₂ ∈ I, (c k₁ * star (c k₂)) * (weylAlt D (s k₁) θ * star (weylAlt D (s k₂) θ))) (fun k₁ _ => continuous_finsetSum I fun k₂ _ => continuous_const.mul ((continuous_weylAlt D (s k₁)).mul (continuous_star.comp (continuous_weylAlt D (s k₂))))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  rw [torusIntegral_finsetSum r I (f := fun k₂ θ => (c k₁ * star (c k₂)) * (weylAlt D (s k₁) θ * star (weylAlt D (s k₂) θ))) (fun k₂ _ => continuous_const.mul ((continuous_weylAlt D (s k₁)).mul (continuous_star.comp (continuous_weylAlt D (s k₂))))), Finset.mul_sum]
  have hinner : ∑ k₂ ∈ I, ((1 : ℂ) / ((Fintype.card D.W : ℂ) * (2 * Real.pi : ℂ) ^ r)) * torusIntegral r (fun θ => (c k₁ * star (c k₂)) * (weylAlt D (s k₁) θ * star (weylAlt D (s k₂) θ))) = ∑ k₂ ∈ I, if k₂ = k₁ then c k₁ * star (c k₁) else 0 :=
    Finset.sum_congr rfl fun k₂ hk₂ => by
      rw [torusIntegral_const_mul, ← mul_assoc, mul_comm ((1 : ℂ) / _), mul_assoc, compact_weylAlt_orthogonality D (hs k₁ hk₁) (hs k₂ hk₂)]
      by_cases h12 : k₂ = k₁; · subst h12; simp
      · simp [h12, show s k₁ ≠ s k₂ from fun h => h12 (hinj k₁ hk₁ k₂ hk₂ h).symm]
  rw [hinner, Finset.sum_ite_eq' I k₁]; simp [hk₁]

end
end EverythingIsALie.CompactLie