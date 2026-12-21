/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.Lie.Algebras.SimpleLieData

/-!
# Weyl-Invariant Cubic Anomaly Classification Across All Simple Lie Algebras
Pure representation-theoretic & Weyl-group invariant-theory proof over `ℚ` (zero `Bool` tables):
1. `HomogCubic`, polarization (`six_mul_trilin_eq_eval`), `homogCubic_vanishes_of_neg_invariant`.
2. `weyl_contains_neg_one_for_A1_Bn_Cn_D2k_G2_F4_E7_E8`: Explicit `-id ∈ W(𝔤)` from simple
   reflections.
3. `weyl_Dm_invariant_cubic_eq_zero_of_ge_four` (sharp at `D₃`) & `weyl_E6_invariant_cubic_eq_zero`.
4. `an_ge2_has_nonzero_weyl_invariant_cubic` & `weyl_invariant_cubic_classification`.
-/

namespace EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix

/-! ### 1. Homogeneous Cubic Polynomials & Polarization on `ℚ^r` -/
/-- Homogeneous degree-3 polynomial on `ℚ^r` represented by its symmetric 3-tensor `coeff`. -/
structure HomogCubic (r : ℕ) where
  coeff : Fin r → Fin r → Fin r → ℚ
  symm12 : ∀ i j k, coeff j i k = coeff i j k
  symm23 : ∀ i j k, coeff i k j = coeff i j k

namespace HomogCubic
def eval {r : ℕ} (P : HomogCubic r) (x : Fin r → ℚ) : ℚ := ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, P.coeff i j k * x i * x j * x k
def trilin {r : ℕ} (P : HomogCubic r) (x y z : Fin r → ℚ) : ℚ := ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, P.coeff i j k * x i * y j * z k
lemma symm13 {r : ℕ} (P : HomogCubic r) (i j k : Fin r) : P.coeff k j i = P.coeff i j k := by rw [P.symm23 k i j, P.symm12 i k j, P.symm23 i j k]
theorem eval_smul {r : ℕ} (P : HomogCubic r) (t : ℚ) (x : Fin r → ℚ) : P.eval (t • x) = t ^ 3 * P.eval x := by
  simp only [eval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem eval_neg {r : ℕ} (P : HomogCubic r) (x : Fin r → ℚ) : P.eval (-x) = -P.eval x := by
  have h := P.eval_smul (-1) x; rw [show (-1 : ℚ) • x = -x by funext i; simp] at h; linarith
theorem eval_eq_zero_of_neg_eq {r : ℕ} (P : HomogCubic r) {x : Fin r → ℚ} (hNeg : P.eval (-x) = P.eval x) : P.eval x = 0 := by
  have := P.eval_neg x; linarith
private lemma trilin_swap12 {r : ℕ} (P : HomogCubic r) (x y z : Fin r → ℚ) : P.trilin y x z = P.trilin x y z := by
  unfold trilin; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [P.symm12]; ring
private lemma trilin_swap23 {r : ℕ} (P : HomogCubic r) (x y z : Fin r → ℚ) : P.trilin x z y = P.trilin x y z := by
  unfold trilin; refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [P.symm23]; ring
/-- Cubic polarization: `6 T(x,y,z) = P(x+y+z) - P(x+y) - P(x+z) - P(y+z) + P(x) + P(y) + P(z)`. -/
theorem six_mul_trilin_eq_eval {r : ℕ} (P : HomogCubic r) (x y z : Fin r → ℚ) :
    6 * P.trilin x y z = P.eval (x + y + z) - P.eval (x + y) - P.eval (x + z) - P.eval (y + z) + P.eval x + P.eval y + P.eval z := by
  have hSum : P.eval (x + y + z) - P.eval (x + y) - P.eval (x + z) - P.eval (y + z) + P.eval x + P.eval y + P.eval z =
      P.trilin x y z + P.trilin x z y + P.trilin y x z + P.trilin y z x + P.trilin z x y + P.trilin z y x := by
    simp only [eval, trilin, Pi.add_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hSum, P.trilin_swap23 z x y, P.trilin_swap12 x z y, P.trilin_swap23 y x z, P.trilin_swap12 x y z, P.trilin_swap23 x y z]; ring
theorem trilin_invariant_of_eval_invariant {r : ℕ} (P : HomogCubic r) (f : (Fin r → ℚ) → (Fin r → ℚ))
    (hadd : ∀ u v, f (u + v) = f u + f v) (hinv : ∀ u, P.eval (f u) = P.eval u) (x y z : Fin r → ℚ) :
    P.trilin (f x) (f y) (f z) = P.trilin x y z := by
  have h1 := P.six_mul_trilin_eq_eval (f x) (f y) (f z); have h2 := P.six_mul_trilin_eq_eval x y z
  rw [show f x + f y + f z = f (x + y + z) by rw [hadd, hadd], ← hadd x y, ← hadd x z, ← hadd y z,
    hinv, hinv, hinv, hinv, hinv, hinv, hinv] at h1; linarith
end HomogCubic
/-- **Lemma A (`homogCubic_vanishes_of_neg_invariant`):** Any `-id`-invariant cubic vanishes identically. -/
theorem homogCubic_vanishes_of_neg_invariant {r : ℕ} (P : HomogCubic r)
    (hNeg : ∀ x, P.eval (-x) = P.eval x) : ∀ x, P.eval x = 0 := fun x => P.eval_eq_zero_of_neg_eq (hNeg x)

/-! ### 3. Weighted Reflections, Weyl Group Closure & Permutation/Sign-Flip Lemmas -/
def cartanBasisVec {r : ℕ} (a : Fin r) : Fin r → ℚ := fun i => if i = a then 1 else 0
def wdot {r : ℕ} (w u v : Fin r → ℚ) : ℚ := ∑ i : Fin r, w i * u i * v i
def wreflect {r : ℕ} (w α x : Fin r → ℚ) : Fin r → ℚ := fun i => x i - (2 * wdot w α x / wdot w α α) * α i
abbrev reflect {r : ℕ} (α x : Fin r → ℚ) : Fin r → ℚ := wreflect (fun _ => 1) α x
def swapVec {r : ℕ} (a b : Fin r) (x : Fin r → ℚ) : Fin r → ℚ := fun i => if i = a then x b else if i = b then x a else x i
def negSwapVec {r : ℕ} (a b : Fin r) (x : Fin r → ℚ) : Fin r → ℚ := fun i => if i = a then -x b else if i = b then -x a else x i
def flipPairVec {r : ℕ} (a b : Fin r) (x : Fin r → ℚ) : Fin r → ℚ := fun i => if i = a ∨ i = b then -x i else x i
/-- Monoid closure of a set of maps under composition and identity. -/
inductive GenBy {α : Type*} (G : Set (α → α)) : (α → α) → Prop
  | gen {f} : f ∈ G → GenBy G f | id : GenBy G id | comp {f g} : GenBy G f → GenBy G g → GenBy G (f ∘ g)
lemma homogCubic_eval_invariant_of_genBy {r : ℕ} (P : HomogCubic r) {G : Set ((Fin r → ℚ) → (Fin r → ℚ))}
    (hG : ∀ g ∈ G, ∀ x, P.eval (g x) = P.eval x) {f} (hf : GenBy G f) : ∀ x, P.eval (f x) = P.eval x := by
  induction hf with
  | gen h => exact hG _ h | id => intro _; rfl
  | comp _ _ ihf ihg => intro x; exact (ihf _).trans (ihg x)
private lemma trilin_cartanBasisVec {r : ℕ} (P : HomogCubic r) (a b c : Fin r) : P.trilin (cartanBasisVec a) (cartanBasisVec b) (cartanBasisVec c) = P.coeff a b c := by
  unfold HomogCubic.trilin cartanBasisVec; simp
private lemma wreflect_sub_cartanBasisVec {r : ℕ} {w : Fin r → ℚ} {a b : Fin r}
    (hab : a ≠ b) (hwa : w a = 1) (hwb : w b = 1) : wreflect w (cartanBasisVec a - cartanBasisVec b) = swapVec a b := by
  funext x i; have h1 : wdot w (cartanBasisVec a - cartanBasisVec b) x = x a - x b := by simp [wdot, cartanBasisVec, sub_mul, mul_sub, Finset.sum_sub_distrib, hwa, hwb]
  have h2 : wdot w (cartanBasisVec a - cartanBasisVec b) (cartanBasisVec a - cartanBasisVec b) = 2 := by simp [wdot, cartanBasisVec, mul_sub, Finset.sum_sub_distrib, hab, hab.symm, hwa, hwb]; ring
  simp only [wreflect, h1, h2, Pi.sub_apply, cartanBasisVec, swapVec]
  by_cases hia : i = a
  · subst hia; simp [hab]
  · by_cases hib : i = b
    · subst hib; simp [hia]
    · simp [hia, hib]
private lemma wreflect_add_cartanBasisVec {r : ℕ} {w : Fin r → ℚ} {a b : Fin r}
    (hab : a ≠ b) (hwa : w a = 1) (hwb : w b = 1) : wreflect w (cartanBasisVec a + cartanBasisVec b) = negSwapVec a b := by
  funext x i; have h1 : wdot w (cartanBasisVec a + cartanBasisVec b) x = x a + x b := by simp [wdot, cartanBasisVec, add_mul, mul_add, Finset.sum_add_distrib, hwa, hwb]
  have h2 : wdot w (cartanBasisVec a + cartanBasisVec b) (cartanBasisVec a + cartanBasisVec b) = 2 := by simp [wdot, cartanBasisVec, mul_add, Finset.sum_add_distrib, hab, hab.symm, hwa, hwb]; ring
  simp only [wreflect, h1, h2, Pi.add_apply, cartanBasisVec, negSwapVec]
  by_cases hia : i = a
  · subst hia; simp [hab]
  · by_cases hib : i = b
    · subst hib; simp [hia]
    · simp [hia, hib]
private lemma reflect_sub_cartanBasisVec {r : ℕ} {a b : Fin r} (hab : a ≠ b) : reflect (cartanBasisVec a - cartanBasisVec b) = swapVec a b := wreflect_sub_cartanBasisVec hab rfl rfl
private lemma reflect_add_cartanBasisVec {r : ℕ} {a b : Fin r} (hab : a ≠ b) : reflect (cartanBasisVec a + cartanBasisVec b) = negSwapVec a b := wreflect_add_cartanBasisVec hab rfl rfl
private lemma reflect_cartanBasisVec {r : ℕ} (a : Fin r) : reflect (cartanBasisVec a) = flipPairVec a a := by
  funext x i; have h1 : wdot (fun _ => 1) (cartanBasisVec a) x = x a := by simp [wdot, cartanBasisVec]
  have h2 : wdot (fun _ => 1) (cartanBasisVec a) (cartanBasisVec a) = 1 := by simp [wdot, cartanBasisVec]
  simp only [reflect, wreflect, h1, h2, cartanBasisVec, flipPairVec, or_self]
  by_cases hia : i = a
  · subst hia; simp; ring
  · simp [hia]
private lemma wreflect_smul {r : ℕ} (w α : Fin r → ℚ) {c : ℚ} (hc : c ≠ 0) : wreflect w (c • α) = wreflect w α := by
  funext x i
  have h1 : wdot w (c • α) x = c * wdot w α x := by simp [wdot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : wdot w (c • α) (c • α) = c ^ 2 * wdot w α α := by simp [wdot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [wreflect, h1, h2, Pi.smul_apply, smul_eq_mul]; field_simp [hc]
private lemma swapVec_comm {r : ℕ} (a b : Fin r) : swapVec a b = swapVec b a := by funext x i; unfold swapVec; split_ifs <;> simp_all
private lemma swapVec_conj {r : ℕ} {a m b : Fin r} (ham : a ≠ m) (hmb : m ≠ b) (hab : a ≠ b) :
    swapVec a m ∘ swapVec m b ∘ swapVec a m = swapVec a b := by
  funext x i; simp only [Function.comp_apply, swapVec]
  by_cases h1 : i = a <;> by_cases h2 : i = m <;> by_cases h3 : i = b <;> simp [h1, h2, h3, ham, ham.symm, hmb, hmb.symm, hab, hab.symm]
private lemma flipPairVec_eq_negSwap_comp_swap {r : ℕ} {a b : Fin r} (hab : a ≠ b) : negSwapVec a b ∘ swapVec a b = flipPairVec a b := by
  funext x i; simp only [Function.comp_apply, negSwapVec, swapVec, flipPairVec]
  by_cases h1 : i = a <;> by_cases h2 : i = b <;> simp [h1, h2, hab, hab.symm]
private lemma swapVec_conj_flipPairVec {r : ℕ} {p q c : Fin r} (hpq : p ≠ q) (hcp : c ≠ p) (hcq : c ≠ q) :
    swapVec p c ∘ flipPairVec p q ∘ swapVec p c = flipPairVec c q := by
  funext x i; simp only [Function.comp_apply, swapVec, flipPairVec]
  by_cases h1 : i = p <;> by_cases h2 : i = q <;> by_cases h3 : i = c <;> simp [h1, h2, h3, hpq, hpq.symm, hcp, hcp.symm, hcq, hcq.symm]
lemma genBy_swapVec_prefix {r k : ℕ} (hkr : k ≤ r) {G : Set ((Fin r → ℚ) → (Fin r → ℚ))}
    (hadj : ∀ (i : ℕ) (hi : i + 1 < k), swapVec ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ∈ G)
    (u v : Fin k) : GenBy G (swapVec ⟨u.1, by omega⟩ ⟨v.1, by omega⟩) := by
  have hlt : ∀ d (a b : Fin k), b.1 - a.1 = d → a.1 < b.1 → GenBy G (swapVec ⟨a.1, by omega⟩ ⟨b.1, by omega⟩) := by
    intro d; induction d with
    | zero => intro _ _ _ h; omega
    | succ m ih =>
      intro a b hd h; by_cases hm : m = 0
      · rw [show (⟨b.1, by omega⟩ : Fin r) = ⟨a.1 + 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact GenBy.gen (hadj a.1 (by omega))
      · rw [← swapVec_conj (r := r) (a := ⟨a.1, by omega⟩) (m := ⟨a.1 + 1, by omega⟩) (b := ⟨b.1, by omega⟩)
          (by intro e; have := congrArg Fin.val e; simp at this) (by intro e; have := congrArg Fin.val e; simp at this; omega)
          (by intro e; have := congrArg Fin.val e; simp at this; omega)]
        exact GenBy.comp (GenBy.gen (hadj a.1 (by omega)))
          (GenBy.comp (ih ⟨a.1 + 1, by omega⟩ b (by simp; omega) (by simp; omega)) (GenBy.gen (hadj a.1 (by omega))))
  by_cases huv : u = v
  · subst huv; rw [show swapVec (⟨u.1, by omega⟩ : Fin r) ⟨u.1, by omega⟩ = id by funext x i; unfold swapVec; split_ifs <;> simp_all]; exact GenBy.id
  · rcases Nat.lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with h | h
    · exact hlt (v.1 - u.1) u v rfl h
    · rw [swapVec_comm]; exact hlt (u.1 - v.1) v u rfl h
lemma genBy_flipPairVec_prefix {r k : ℕ} (hkr : k ≤ r) {G : Set ((Fin r → ℚ) → (Fin r → ℚ))}
    (hswap : ∀ u v : Fin k, GenBy G (swapVec ⟨u.1, by omega⟩ ⟨v.1, by omega⟩))
    {p q : Fin k} (hpq : p ≠ q) (hflip : GenBy G (flipPairVec (r := r) ⟨p.1, by omega⟩ ⟨q.1, by omega⟩))
    {a b : Fin k} (hab : a ≠ b) : GenBy G (flipPairVec (r := r) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩) := by
  have hcomm : ∀ x y : Fin r, flipPairVec x y = flipPairVec y x := fun x y => by funext v i; simp [flipPairVec, or_comm]
  have hStep : ∀ {u v c : Fin k}, u ≠ v → c ≠ v → GenBy G (flipPairVec (r := r) ⟨u.1, by omega⟩ ⟨v.1, by omega⟩) →
      GenBy G (flipPairVec (r := r) ⟨c.1, by omega⟩ ⟨v.1, by omega⟩) := by
    intro u v c huv hcv h; by_cases hcu : c = u
    · rwa [hcu]
    · rw [← swapVec_conj_flipPairVec (p := ⟨u.1, by omega⟩) (q := ⟨v.1, by omega⟩) (c := ⟨c.1, by omega⟩)
        (by simp [Fin.ext_iff, Fin.val_ne_of_ne huv]) (by simp [Fin.ext_iff, Fin.val_ne_of_ne hcu]) (by simp [Fin.ext_iff, Fin.val_ne_of_ne hcv])]
      exact GenBy.comp (hswap u c) (GenBy.comp h (hswap u c))
  by_cases haq : a = q
  · subst haq; rw [hcomm]; exact hStep hpq hab.symm hflip
  · have ha := hStep hpq haq hflip; rw [hcomm] at ha ⊢; exact hStep (Ne.symm haq) (Ne.symm hab) ha

/-! ### 4. Simple Root Systems for All Simple Lie Algebras & Explicit `-id ∈ W` -/
def anSimples (n : ℕ) : Set ((Fin (n + 1) → ℚ) → (Fin (n + 1) → ℚ)) :=
  {f | ∃ i : Fin n, f = reflect (cartanBasisVec ⟨i.1, by omega⟩ - cartanBasisVec ⟨i.1 + 1, by omega⟩)}
def bnSimples (n : ℕ) (hn : 1 ≤ n) : Set ((Fin n → ℚ) → (Fin n → ℚ)) :=
  {f | (∃ (i : ℕ) (hi : i + 1 < n), f = reflect (cartanBasisVec ⟨i, by omega⟩ - cartanBasisVec ⟨i + 1, hi⟩)) ∨ f = reflect (cartanBasisVec ⟨n - 1, by omega⟩)}
def cnSimples (n : ℕ) (hn : 1 ≤ n) : Set ((Fin n → ℚ) → (Fin n → ℚ)) :=
  {f | (∃ (i : ℕ) (hi : i + 1 < n), f = reflect (cartanBasisVec ⟨i, by omega⟩ - cartanBasisVec ⟨i + 1, hi⟩)) ∨ f = reflect ((2 : ℚ) • cartanBasisVec ⟨n - 1, by omega⟩)}
def dnSimples (n : ℕ) (hn : 2 ≤ n) : Set ((Fin n → ℚ) → (Fin n → ℚ)) :=
  {f | (∃ (i : ℕ) (hi : i + 1 < n), f = reflect (cartanBasisVec ⟨i, by omega⟩ - cartanBasisVec ⟨i + 1, hi⟩)) ∨ f = reflect (cartanBasisVec ⟨n - 2, by omega⟩ + cartanBasisVec ⟨n - 1, by omega⟩)}
def g2Weight (i : Fin 2) : ℚ := if i = 0 then 1 else 3
def g2Roots : Fin 2 → (Fin 2 → ℚ) | ⟨0, _⟩ => fun i => if i = 0 then 1 else 0 | ⟨1, _⟩ => fun i => if i = 0 then -(3 / 2) else 1 / 2
def f4Roots : Fin 4 → (Fin 4 → ℚ)
  | ⟨0, _⟩ => cartanBasisVec 1 - cartanBasisVec 2 | ⟨1, _⟩ => cartanBasisVec 2 - cartanBasisVec 3
  | ⟨2, _⟩ => cartanBasisVec 3 | ⟨3, _⟩ => fun i => if i = 0 then 1 / 2 else -(1 / 2)
/-- Unified Bourbaki simple-root constructor for `E_r` (`r = 6, 7, 8`). -/
def enRoot {r : ℕ} (hr : 2 ≤ r) (α0 : Fin r → ℚ) (i : Fin r) : Fin r → ℚ :=
  if i.1 = 0 then α0 else if i.1 = 1 then cartanBasisVec ⟨0, by omega⟩ + cartanBasisVec ⟨1, by omega⟩
  else cartanBasisVec ⟨i.1 - 1, by omega⟩ - cartanBasisVec ⟨i.1 - 2, by omega⟩
def e6Weight (i : Fin 6) : ℚ := if i = 5 then 3 else 1
def e6Alpha0 (i : Fin 6) : ℚ := if i = 0 then 1 / 2 else -(1 / 2)
def e6Roots : Fin 6 → (Fin 6 → ℚ) := enRoot (by omega) e6Alpha0
def e7Weight (i : Fin 7) : ℚ := if i = 6 then 2 else 1
def e7Alpha0 (i : Fin 7) : ℚ := if i = 0 then 1 / 2 else -(1 / 2)
def e7Roots : Fin 7 → (Fin 7 → ℚ) := enRoot (by omega) e7Alpha0
def e8Alpha0 (i : Fin 8) : ℚ := if i = 0 ∨ i = 7 then 1 / 2 else -(1 / 2)
def e8Roots : Fin 8 → (Fin 8 → ℚ) := enRoot (by omega) e8Alpha0
def g2Simples : Set ((Fin 2 → ℚ) → (Fin 2 → ℚ)) := {f | ∃ i, f = wreflect g2Weight (g2Roots i)}
def f4Simples : Set ((Fin 4 → ℚ) → (Fin 4 → ℚ)) := {f | ∃ i, f = reflect (f4Roots i)}
def e6Simples : Set ((Fin 6 → ℚ) → (Fin 6 → ℚ)) := {f | ∃ i, f = wreflect e6Weight (e6Roots i)}
def e7Simples : Set ((Fin 7 → ℚ) → (Fin 7 → ℚ)) := {f | ∃ i, f = wreflect e7Weight (e7Roots i)}
def e8Simples : Set ((Fin 8 → ℚ) → (Fin 8 → ℚ)) := {f | ∃ i, f = reflect (e8Roots i)}
private lemma en_genBy_dsub {r : ℕ} (hr : 3 ≤ r) (w α0 : Fin r → ℚ) (hw : ∀ j : Fin r, j.1 + 1 < r → w j = 1) :
    let G : Set ((Fin r → ℚ) → (Fin r → ℚ)) := {f | ∃ i, f = wreflect w (enRoot (by omega) α0 i)}
    (∀ u v : Fin (r - 1), GenBy G (swapVec ⟨u.1, by omega⟩ ⟨v.1, by omega⟩)) ∧
    (∀ a b : Fin (r - 1), a ≠ b → GenBy G (flipPairVec ⟨a.1, by omega⟩ ⟨b.1, by omega⟩)) := by
  intro G
  have hsw : ∀ u v : Fin (r - 1), GenBy G (swapVec ⟨u.1, by omega⟩ ⟨v.1, by omega⟩) :=
    genBy_swapVec_prefix (by omega) fun i hi => ⟨⟨i + 2, by omega⟩, by
      rw [show enRoot (by omega) α0 ⟨i + 2, by omega⟩ = cartanBasisVec ⟨i + 1, by omega⟩ - cartanBasisVec ⟨i, by omega⟩ by simp [enRoot],
        wreflect_sub_cartanBasisVec (by simp [Fin.ext_iff]) (hw ⟨i + 1, by omega⟩ (by simp; omega)) (hw ⟨i, by omega⟩ (by simp; omega)), swapVec_comm]⟩
  have h01 : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hf01 : GenBy G (flipPairVec (r := r) ⟨0, by omega⟩ ⟨1, by omega⟩) := by
    rw [← flipPairVec_eq_negSwap_comp_swap h01, ← wreflect_add_cartanBasisVec h01 (hw ⟨0, by omega⟩ (by simp; omega)) (hw ⟨1, by omega⟩ (by simp; omega)),
      show cartanBasisVec ⟨0, by omega⟩ + cartanBasisVec ⟨1, by omega⟩ = enRoot (by omega) α0 ⟨1, by omega⟩ by simp [enRoot]]
    exact GenBy.comp (GenBy.gen ⟨⟨1, by omega⟩, rfl⟩) (hsw ⟨0, by omega⟩ ⟨1, by omega⟩)
  exact ⟨hsw, fun a b hab => genBy_flipPairVec_prefix (by omega) hsw (p := ⟨0, by omega⟩) (q := ⟨1, by omega⟩) (by simp [Fin.ext_iff]) hf01 hab⟩
theorem weyl_Bn_Cn_contains_neg_id (n : ℕ) (hn : 1 ≤ n) :
    GenBy (bnSimples n hn) (fun x => -x) ∧ GenBy (cnSimples n hn) (fun x => -x) := by
  have h2 : reflect ((2 : ℚ) • cartanBasisVec (r := n) ⟨n - 1, by omega⟩) = reflect (cartanBasisVec ⟨n - 1, by omega⟩) := wreflect_smul _ _ (by norm_num)
  have hEqBC : bnSimples n hn = cnSimples n hn := by ext f; simp only [bnSimples, cnSimples, Set.mem_ofPred_eq, h2]
  rw [← hEqBC]; suffices h : GenBy (bnSimples n hn) (fun x => -x) from ⟨h, h⟩
  have hswap : ∀ u v : Fin n, GenBy (bnSimples n hn) (swapVec u v) :=
    genBy_swapVec_prefix le_rfl fun i hi => Or.inl ⟨i, hi, (reflect_sub_cartanBasisVec (by simp [Fin.ext_iff])).symm⟩
  have hlast : GenBy (bnSimples n hn) (flipPairVec ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩) := by rw [← reflect_cartanBasisVec]; exact GenBy.gen (Or.inr rfl)
  have hflip : ∀ a : Fin n, GenBy (bnSimples n hn) (flipPairVec a a) := fun a => by
    by_cases h : a = ⟨n - 1, by omega⟩
    · rwa [h]
    · rw [show flipPairVec a a = swapVec a ⟨n - 1, by omega⟩ ∘ flipPairVec ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ∘ swapVec a ⟨n - 1, by omega⟩ by
        funext x i; simp only [Function.comp_apply, swapVec, flipPairVec, or_self]
        by_cases h1 : i = a <;> by_cases h2 : i = ⟨n - 1, by omega⟩ <;> simp [h1, h2, h, Ne.symm h]]
      exact GenBy.comp (hswap _ _) (GenBy.comp hlast (hswap _ _))
  have hS : ∀ S : Finset (Fin n), GenBy (bnSimples n hn) (fun x i => if i ∈ S then -x i else x i) := fun S =>
    Finset.induction_on S (by exact GenBy.id) fun a s has ih => by
      rw [show (fun (x : Fin n → ℚ) i => if i ∈ insert a s then -x i else x i) = flipPairVec a a ∘ (fun (x : Fin n → ℚ) i => if i ∈ s then -x i else x i) by
        funext x i; simp only [Function.comp_apply, flipPairVec, or_self, Finset.mem_insert]
        by_cases h1 : i = a
        · subst h1; simp [has]
        · simp [h1]]
      exact GenBy.comp (hflip a) ih
  rw [show (fun x : Fin n → ℚ => -x) = (fun x i => if i ∈ (Finset.univ : Finset (Fin n)) then -x i else x i) by funext x i; simp]
  exact hS Finset.univ
lemma dn_genBy_flipPairVec {n : ℕ} (hn : 2 ≤ n) {a b : Fin n} (hab : a ≠ b) : GenBy (dnSimples n hn) (flipPairVec a b) := by
  have hswap : ∀ u v : Fin n, GenBy (dnSimples n hn) (swapVec u v) :=
    genBy_swapVec_prefix le_rfl fun i hi => Or.inl ⟨i, hi, (reflect_sub_cartanBasisVec (by simp [Fin.ext_iff])).symm⟩
  let p : Fin n := ⟨n - 2, by omega⟩; let q : Fin n := ⟨n - 1, by omega⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]; omega
  have hfp : GenBy (dnSimples n hn) (flipPairVec p q) := by
    rw [← flipPairVec_eq_negSwap_comp_swap hpq, ← reflect_add_cartanBasisVec hpq]; exact GenBy.comp (GenBy.gen (Or.inr rfl)) (hswap p q)
  exact genBy_flipPairVec_prefix le_rfl hswap hpq hfp hab
theorem weyl_D2k_contains_neg_id (k : ℕ) (hk : 1 ≤ k) : GenBy (dnSimples (2 * k) (by omega)) (fun x => -x) := by
  have hpref : ∀ m ≤ k, GenBy (dnSimples (2 * k) (by omega)) (fun x i => if i.1 < 2 * m then -x i else x i) := by
    intro m; induction m with
    | zero => intro _; exact GenBy.id
    | succ j ih =>
      intro hj; let a : Fin (2 * k) := ⟨2 * j, by omega⟩; let b : Fin (2 * k) := ⟨2 * j + 1, by omega⟩
      rw [show (fun (x : Fin (2 * k) → ℚ) i => if i.1 < 2 * (j + 1) then -x i else x i) =
          flipPairVec a b ∘ (fun (x : Fin (2 * k) → ℚ) i => if i.1 < 2 * j then -x i else x i) by
        funext x i; simp only [Function.comp_apply, flipPairVec]
        by_cases h1 : i = a
        · subst h1; simp [a]
        · by_cases h2 : i = b
          · subst h2; simp [b, show ¬(2 * j + 1 < 2 * j) by omega, show 2 * j + 1 < 2 * (j + 1) by omega]
          · have h1' : i.1 ≠ 2 * j := fun hv => h1 (Fin.ext hv); have h2' : i.1 ≠ 2 * j + 1 := fun hv => h2 (Fin.ext hv)
            simp [h1, h2, show (i.1 < 2 * (j + 1)) ↔ (i.1 < 2 * j) by omega]]
      exact GenBy.comp (dn_genBy_flipPairVec (by omega) (by intro e; have := congrArg Fin.val e; dsimp [a, b] at this; omega)) (ih (by omega))
  rw [show (fun x : Fin (2 * k) → ℚ => -x) = (fun x i => if i.1 < 2 * k then -x i else x i) by funext x i; simp [i.2]]
  exact hpref k le_rfl
private lemma weyl_E8_contains_neg_id : GenBy e8Simples (fun x => -x) := by
  have hfp := (en_genBy_dsub (r := 8) (by omega) (fun _ => 1) e8Alpha0 (fun _ _ => rfl)).2
  let g8 := flipPairVec (r := 8) 0 1 ∘ flipPairVec 2 3 ∘ flipPairVec 4 5
  have hg8 : GenBy e8Simples g8 := GenBy.comp (hfp 0 1 (by decide)) (GenBy.comp (hfp 2 3 (by decide)) (hfp 4 5 (by decide)))
  let t8 (x : Fin 8 → ℚ) (i : Fin 8) : ℚ :=
    let d := (x 0 - x 1 - x 2 - x 3 - x 4 - x 5 - x 6 + x 7) / 4
    if i = 0 ∨ i = 7 then x i - d else x i + d
  have ht8 : GenBy e8Simples t8 := by
    rw [show t8 = reflect (e8Roots 0) by funext x j; fin_cases j <;> simp [t8, wreflect, wdot, e8Roots, enRoot, e8Alpha0, Fin.sum_univ_eight] <;> ring]
    exact GenBy.gen ⟨0, rfl⟩
  let u8 (x : Fin 8 → ℚ) (i : Fin 8) : ℚ :=
    let d := (-x 0 + x 1 + x 2 + x 3 + x 4 + x 5 - x 6 + x 7) / 4
    if i = 0 then -x 0 - d else if i = 6 then x 6 + d else if i = 7 then x 7 - d else -x i + d
  have hu8 : GenBy e8Simples u8 := by
    rw [show u8 = t8 ∘ g8 by funext x j; fin_cases j <;> simp [t8, g8, u8, flipPairVec]]; exact GenBy.comp ht8 hg8
  let v8 (x : Fin 8 → ℚ) (i : Fin 8) : ℚ :=
    let d := (x 0 - x 1 - x 2 - x 3 - x 4 - x 5 - x 6 + x 7) / 4; let e := (x 7 - x 6) / 2
    if i = 0 then -x 0 + d - e else if i = 6 then x 6 + d + e else if i = 7 then x 7 - d - e else -x i - d + e
  have hv8 : GenBy e8Simples v8 := by
    rw [show v8 = u8 ∘ t8 by funext x j; fin_cases j <;> (dsimp only [Function.comp_apply, u8, t8, v8]; simp only [Fin.ext_iff]; norm_num; ring)]
    exact GenBy.comp hu8 ht8
  have hh8 : GenBy e8Simples (swapVec (r := 8) 6 7) := by
    rw [show swapVec (r := 8) 6 7 = u8 ∘ v8 by funext x j; fin_cases j <;> (dsimp only [Function.comp_apply, u8, v8, swapVec]; simp only [Fin.ext_iff]; norm_num; ring)]
    exact GenBy.comp hu8 hv8
  rw [show (fun x : Fin 8 → ℚ => -x) = g8 ∘ flipPairVec (r := 8) 0 6 ∘ swapVec 6 7 ∘ flipPairVec 0 6 ∘ swapVec 6 7 by
    funext x j; fin_cases j <;> simp [g8, flipPairVec, swapVec]]
  exact GenBy.comp hg8 (GenBy.comp (hfp 0 6 (by decide)) (GenBy.comp hh8 (GenBy.comp (hfp 0 6 (by decide)) hh8)))
/-- **Theorem B (`weyl_contains_neg_one_for_A1_Bn_Cn_D2k_G2_F4_E7_E8`):**
Explicit reflection-word proofs that `-id` lies in the Weyl group generated by the actual
simple reflections for `A₁`, all `B_n`, all `C_n`, all `D_{2k}`, `G₂`, `F₄`, `E₇`, and `E₈`. -/
theorem weyl_contains_neg_one_for_A1_Bn_Cn_D2k_G2_F4_E7_E8 :
    (∃ f, GenBy (anSimples 1) f ∧ ∀ x : Fin 2 → ℚ, x 0 + x 1 = 0 → f x = -x) ∧
    (∀ n (hn : 1 ≤ n), GenBy (bnSimples n hn) (fun x => -x)) ∧ (∀ n (hn : 1 ≤ n), GenBy (cnSimples n hn) (fun x => -x)) ∧
    (∀ k (hk : 1 ≤ k), GenBy (dnSimples (2 * k) (by omega)) (fun x => -x)) ∧
    GenBy g2Simples (fun x => -x) ∧ GenBy f4Simples (fun x => -x) ∧ GenBy e7Simples (fun x => -x) ∧ GenBy e8Simples (fun x => -x) := by
  refine ⟨?_, fun n hn => (weyl_Bn_Cn_contains_neg_id n hn).1, fun n hn => (weyl_Bn_Cn_contains_neg_id n hn).2, weyl_D2k_contains_neg_id, ?_, ?_, ?_, weyl_E8_contains_neg_id⟩
  · refine ⟨reflect (cartanBasisVec 0 - cartanBasisVec 1), GenBy.gen ⟨⟨0, by omega⟩, rfl⟩, fun x hx => ?_⟩
    rw [reflect_sub_cartanBasisVec (by decide)]; funext i; fin_cases i <;> simp [swapVec] <;> linarith
  · let s0 := wreflect g2Weight (g2Roots 0); let s1 := wreflect g2Weight (g2Roots 1)
    rw [show (fun x : Fin 2 → ℚ => -x) = (s0 ∘ s1) ∘ (s0 ∘ s1) ∘ (s0 ∘ s1) by
      funext x i; fin_cases i <;> simp [s0, s1, wreflect, wdot, g2Weight, g2Roots, Fin.sum_univ_two] <;> ring]
    have h01 : GenBy g2Simples (s0 ∘ s1) := GenBy.comp (GenBy.gen ⟨0, rfl⟩) (GenBy.gen ⟨1, rfl⟩)
    exact GenBy.comp h01 (GenBy.comp h01 h01)
  · let s := fun i => reflect (f4Roots i); have h : ∀ i, GenBy f4Simples (s i) := fun i => GenBy.gen ⟨i, rfl⟩
    have hf3 : GenBy f4Simples (flipPairVec (r := 4) 3 3) := by
      rw [show flipPairVec (r := 4) 3 3 = s 2 by funext x i; fin_cases i <;> simp [s, flipPairVec, wreflect, wdot, f4Roots, cartanBasisVec]; ring]; exact h 2
    have hf2 : GenBy f4Simples (flipPairVec (r := 4) 2 2) := by
      rw [show flipPairVec (r := 4) 2 2 = s 1 ∘ flipPairVec 3 3 ∘ s 1 by funext x i; fin_cases i <;> simp [s, flipPairVec, wreflect, wdot, f4Roots, cartanBasisVec, Fin.sum_univ_four] <;> ring]
      exact GenBy.comp (h 1) (GenBy.comp hf3 (h 1))
    have hf1 : GenBy f4Simples (flipPairVec (r := 4) 1 1) := by
      rw [show flipPairVec (r := 4) 1 1 = s 0 ∘ flipPairVec 2 2 ∘ s 0 by funext x i; fin_cases i <;> simp [s, flipPairVec, wreflect, wdot, f4Roots, cartanBasisVec, Fin.sum_univ_four] <;> ring]
      exact GenBy.comp (h 0) (GenBy.comp hf2 (h 0))
    let f123 := flipPairVec (r := 4) 1 1 ∘ flipPairVec 2 2 ∘ flipPairVec 3 3
    have hf : GenBy f4Simples (s 3 ∘ f123) := GenBy.comp (h 3) (GenBy.comp hf1 (GenBy.comp hf2 hf3))
    rw [show (fun x : Fin 4 → ℚ => -x) = (s 3 ∘ f123) ∘ (s 3 ∘ f123) ∘ (s 3 ∘ f123) by
      funext x i; fin_cases i <;> simp [s, f123, flipPairVec, wreflect, wdot, f4Roots, Fin.sum_univ_four] <;> ring]
    exact GenBy.comp hf (GenBy.comp hf hf)
  · have hfp := (en_genBy_dsub (r := 7) (by omega) e7Weight e7Alpha0 (fun j hj => by fin_cases j <;> simp_all [e7Weight])).2
    let g7 := flipPairVec (r := 7) 0 1 ∘ flipPairVec 2 3 ∘ flipPairVec 4 5
    let t7 (x : Fin 7 → ℚ) (i : Fin 7) : ℚ :=
      let d := (x 0 - x 1 - x 2 - x 3 - x 4 - x 5 - 2 * x 6) / 4
      if i = 0 then -x 0 + d else if i = 6 then x 6 + d else -x i - d
    have ht7 : GenBy e7Simples t7 := by
      rw [show t7 = g7 ∘ wreflect e7Weight (e7Roots 0) by funext x j; fin_cases j <;> simp [g7, t7, flipPairVec, wreflect, wdot, e7Weight, e7Roots, enRoot, e7Alpha0, Fin.sum_univ_seven] <;> ring]
      exact GenBy.comp (GenBy.comp (hfp 0 1 (by decide)) (GenBy.comp (hfp 2 3 (by decide)) (hfp 4 5 (by decide)))) (GenBy.gen ⟨0, rfl⟩)
    rw [show (fun x : Fin 7 → ℚ => -x) = t7 ∘ t7 ∘ t7 by funext x j; fin_cases j <;> simp [t7] <;> ring]
    exact GenBy.comp ht7 (GenBy.comp ht7 ht7)

/-! ### 5. Complex-Rep Cubic Vanishing: `D_{m ≥ 4}` (All `m ≥ 4`) and `E₆` -/
private lemma exists_fourth_in_finset {r : ℕ} (S : Finset (Fin r)) (hS : 4 ≤ S.card) (i j k : Fin r) :
    ∃ ℓ ∈ S, ℓ ≠ i ∧ ℓ ≠ j ∧ ℓ ≠ k := by
  by_contra h; push Not at h
  have hcard := Finset.card_le_card (show S ⊆ {i, j, k} from fun x hx => by
    by_cases h1 : x = i
    · simp [h1]
    · by_cases h2 : x = j
      · simp [h2]
      · simp [h x hx h1 h2])
  have h3 : ({i, j, k} : Finset (Fin r)).card ≤ 3 :=
    le_trans (Finset.card_insert_le _ _) (by have := Finset.card_insert_le j {k}; simp at this ⊢; omega)
  omega
private lemma coeff_eq_zero_of_flipPair_sign {r : ℕ} (P : HomogCubic r) {i j k a b : Fin r}
    (hinv : ∀ x, P.eval (flipPairVec a b x) = P.eval x)
    (hsign : (if i = a ∨ i = b then (-1 : ℚ) else 1) * (if j = a ∨ j = b then (-1 : ℚ) else 1) *
      (if k = a ∨ k = b then (-1 : ℚ) else 1) = -1) : P.coeff i j k = 0 := by
  have hfb : ∀ c, flipPairVec a b (cartanBasisVec c) = (if c = a ∨ c = b then (-1 : ℚ) else 1) • cartanBasisVec c := fun c => by
    funext t; unfold flipPairVec cartanBasisVec; by_cases htc : t = c
    · subst htc; split_ifs <;> simp_all
    · simp [htc]
  have hsmul : ∀ (s₁ s₂ s₃ : ℚ) u v w, P.trilin (s₁ • u) (s₂ • v) (s₃ • w) = (s₁ * s₂ * s₃) * P.trilin u v w := by
    intro s₁ s₂ s₃ u v w; simp only [HomogCubic.trilin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h := P.trilin_invariant_of_eval_invariant (flipPairVec a b)
    (fun u v => by funext t; unfold flipPairVec; by_cases ht : t = a ∨ t = b <;> simp [ht]; ring) hinv (cartanBasisVec i) (cartanBasisVec j) (cartanBasisVec k)
  rw [hfb, hfb, hfb, hsmul, trilin_cartanBasisVec, hsign] at h; linarith
private lemma coeff_eq_zero_on_finset_of_flipPair {r : ℕ} (P : HomogCubic r) (S : Finset (Fin r))
    (hS : 4 ≤ S.card) (hfp : ∀ {a b}, a ∈ S → b ∈ S → a ≠ b → ∀ x, P.eval (flipPairVec a b x) = P.eval x)
    {i j k : Fin r} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) : P.coeff i j k = 0 := by
  obtain ⟨ℓ, hℓ, hℓi, hℓj, hℓk⟩ := exists_fourth_in_finset S hS i j k
  by_cases hij : i = j
  · subst hij; refine coeff_eq_zero_of_flipPair_sign P (hfp hk hℓ hℓk.symm) ?_
    by_cases hik : i = k <;> simp [hik, hℓi.symm, hℓk.symm]
  · by_cases hik : i = k
    · subst hik; exact coeff_eq_zero_of_flipPair_sign P (hfp hj hℓ hℓj.symm) (by simp [hij, hℓi.symm, hℓj.symm])
    · refine coeff_eq_zero_of_flipPair_sign P (hfp hi hℓ hℓi.symm) ?_
      by_cases hjk : j = k <;> simp [Ne.symm hij, Ne.symm hik, hℓi.symm, hℓj.symm, hℓk.symm]
/-- **Theorem C (`weyl_Dm_invariant_cubic_eq_zero_of_ge_four`):**
For **every `m ≥ 4`** and every `W(D_m)`-invariant `P : HomogCubic m`, `∀ x, P.eval x = 0`. -/
theorem weyl_Dm_invariant_cubic_eq_zero_of_ge_four {m : ℕ} (hm : 4 ≤ m) (P : HomogCubic m)
    (hW : ∀ g ∈ dnSimples m (by omega), ∀ x, P.eval (g x) = P.eval x) : ∀ x, P.eval x = 0 := by
  have hc : ∀ i j k : Fin m, P.coeff i j k = 0 := fun i j k =>
    coeff_eq_zero_on_finset_of_flipPair P Finset.univ (by simp; omega)
      (fun _ _ hab => homogCubic_eval_invariant_of_genBy P hW (dn_genBy_flipPairVec (by omega) hab))
      (Finset.mem_univ i) (Finset.mem_univ j) (Finset.mem_univ k)
  intro x; simp [HomogCubic.eval, hc]
/-- **Sharpness Witness (`D₃ ≅ A₃ = 𝔰𝔲(4)`):** `P(x) = 6 x₀ x₁ x₂` is `W(D₃)`-invariant and nonzero. -/
theorem d3_weyl_invariant_cubic_nonzero_witness :
    ∃ P : HomogCubic 3, (∀ g ∈ dnSimples 3 (by omega), ∀ x, P.eval (g x) = P.eval x) ∧
      P.eval (fun _ => 1) = 6 ∧ P.eval (fun _ => 1) ≠ 0 := by
  let P : HomogCubic 3 :=
    { coeff := fun i j k => if i ≠ j ∧ j ≠ k ∧ i ≠ k then 1 else 0
      symm12 := fun i j k => by by_cases h1 : i = j <;> by_cases h2 : j = k <;> by_cases h3 : i = k <;> simp [h1, h2, h3, Ne.symm]
      symm23 := fun i j k => by by_cases h1 : i = j <;> by_cases h2 : j = k <;> by_cases h3 : i = k <;> simp [h1, h2, h3, Ne.symm] }
  have heval : ∀ x : Fin 3 → ℚ, P.eval x = 6 * x 0 * x 1 * x 2 := fun x => by simp [P, HomogCubic.eval, Fin.sum_univ_three]; ring
  have hne : (0 : Fin 3) ≠ 1 ∧ (1 : Fin 3) ≠ 0 ∧ (0 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 0 ∧ (1 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 1 := by decide
  refine ⟨P, fun g hg x => ?_, by rw [heval]; norm_num, by rw [heval]; norm_num⟩
  rcases hg with ⟨i, hi, rfl⟩ | rfl
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [reflect_sub_cartanBasisVec (by simp), heval, heval]
      change 6 * swapVec 0 1 x 0 * swapVec 0 1 x 1 * swapVec 0 1 x 2 = _; simp only [swapVec, hne, ↓reduceIte]; ring
    · rw [reflect_sub_cartanBasisVec (by simp), heval, heval]
      change 6 * swapVec 1 2 x 0 * swapVec 1 2 x 1 * swapVec 1 2 x 2 = _; simp only [swapVec, hne, ↓reduceIte]; ring
  · rw [reflect_add_cartanBasisVec (by decide), heval, heval]
    change 6 * negSwapVec 1 2 x 0 * negSwapVec 1 2 x 1 * negSwapVec 1 2 x 2 = _; simp only [negSwapVec, hne, ↓reduceIte]; ring
/-- **Theorem D (`weyl_E6_invariant_cubic_eq_zero`):**
Every `W(E₆)`-invariant homogeneous degree-3 polynomial `P : HomogCubic 6` vanishes identically. -/
theorem weyl_E6_invariant_cubic_eq_zero (P : HomogCubic 6)
    (hW : ∀ g ∈ e6Simples, ∀ x, P.eval (g x) = P.eval x) : ∀ x, P.eval x = 0 := by
  have hd5 := en_genBy_dsub (r := 6) (by omega) e6Weight e6Alpha0 (fun j hj => by fin_cases j <;> simp_all [e6Weight])
  let S5 : Finset (Fin 6) := Finset.univ.erase 5
  have hlt5 : ∀ i ∈ S5, i.1 < 5 := fun i hi => by have : i.1 ≠ 5 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h); omega
  have hfp : ∀ {a b : Fin 6}, a ∈ S5 → b ∈ S5 → a ≠ b → ∀ x, P.eval (flipPairVec a b x) = P.eval x :=
    fun {a b} ha hb hab => homogCubic_eval_invariant_of_genBy P hW (hd5.2 ⟨a.1, hlt5 a ha⟩ ⟨b.1, hlt5 b hb⟩ (by intro e; exact hab (Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) e))))
  have hS5c : 4 ≤ S5.card := by decide
  have hc555 : ∀ {i j k}, i ∈ S5 → j ∈ S5 → k ∈ S5 → P.coeff i j k = 0 := fun hi hj hk => coeff_eq_zero_on_finset_of_flipPair P S5 hS5c hfp hi hj hk
  have hc_ij5 : ∀ i ∈ S5, ∀ j ∈ S5, i ≠ j → P.coeff i j 5 = 0 := fun i hi j hj hij => by
    obtain ⟨ℓ, hℓ, hℓi, hℓj, _⟩ := exists_fourth_in_finset S5 hS5c i j 5
    exact coeff_eq_zero_of_flipPair_sign P (hfp hi hℓ hℓi.symm) (by simp [Ne.symm hij, hℓj.symm, (Finset.mem_erase.mp hi).1.symm, (Finset.mem_erase.mp hℓ).1.symm])
  have hc_i55 : ∀ i ∈ S5, P.coeff i 5 5 = 0 := fun i hi => by
    obtain ⟨ℓ, hℓ, hℓi, _, _⟩ := exists_fourth_in_finset S5 hS5c i 5 5
    exact coeff_eq_zero_of_flipPair_sign P (hfp hi hℓ hℓi.symm) (by simp [(Finset.mem_erase.mp hi).1.symm, (Finset.mem_erase.mp hℓ).1.symm])
  have hc_ii5 : ∀ i ∈ S5, P.coeff i i 5 = P.coeff 0 0 5 := fun i hi => by
    have hinv := P.trilin_invariant_of_eval_invariant (swapVec 0 i)
      (fun u v => by funext t; unfold swapVec; by_cases h1 : t = 0 <;> simp [h1]; by_cases h2 : t = i <;> simp [h2])
      (homogCubic_eval_invariant_of_genBy P hW (hd5.1 0 ⟨i.1, hlt5 i hi⟩)) (cartanBasisVec 0) (cartanBasisVec 0) (cartanBasisVec 5)
    have h5ne := (Finset.mem_erase.mp hi).1
    rw [show swapVec (r := 6) 0 i (cartanBasisVec 0) = cartanBasisVec i by funext j; unfold swapVec cartanBasisVec; by_cases h1 : j = 0 <;> by_cases h2 : j = i <;> simp_all [Ne.symm],
      show swapVec (r := 6) 0 i (cartanBasisVec 5) = cartanBasisVec 5 by funext j; unfold swapVec cartanBasisVec; split_ifs <;> simp_all,
      trilin_cartanBasisVec, trilin_cartanBasisVec] at hinv; exact hinv
  set a : ℚ := P.coeff 0 0 5; set b : ℚ := P.coeff 5 5 5
  have hPform : ∀ x : Fin 6 → ℚ, P.eval x = 3 * a * x 5 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) + b * x 5 ^ 3 := by
    intro x; have hsplit : ∀ f : Fin 6 → ℚ, (∑ i : Fin 6, f i) = f 5 + ∑ i ∈ S5, f i := fun f => (Finset.add_sum_erase Finset.univ f (Finset.mem_univ 5)).symm
    have hS5 : ∀ f : Fin 6 → ℚ, ∑ i ∈ S5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := fun f => by have hEq := hsplit f; rw [Fin.sum_univ_six] at hEq; linarith
    have hdiag : ∑ i ∈ S5, ∑ j ∈ S5, P.coeff i j 5 * x i * x j * x 5 = a * x 5 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) := by
      rw [Finset.sum_congr rfl fun i hi => by rw [Finset.sum_eq_single i (fun j hj hji => by rw [hc_ij5 i hi j hj hji.symm]; ring) (fun h => absurd hi h), hc_ii5 i hi], hS5]; ring
    unfold HomogCubic.eval; rw [hsplit]; simp_rw [hsplit]
    have hz1 : ∑ i ∈ S5, ∑ j ∈ S5, ∑ k ∈ S5, P.coeff i j k * x i * x j * x k = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk => by rw [hc555 hi hj hk]; ring
    have hz2 : ∑ i ∈ S5, P.coeff i 5 5 * x i * x 5 * x 5 = 0 := Finset.sum_eq_zero fun i hi => by rw [hc_i55 i hi]; ring
    have hz3 : ∑ j ∈ S5, P.coeff 5 j 5 * x 5 * x j * x 5 = 0 := Finset.sum_eq_zero fun j hj => by rw [P.symm12, hc_i55 j hj]; ring
    have hz4 : ∑ k ∈ S5, P.coeff 5 5 k * x 5 * x 5 * x k = 0 := Finset.sum_eq_zero fun k hk => by rw [P.symm13, hc_i55 k hk]; ring
    have hd2 : ∑ i ∈ S5, ∑ k ∈ S5, P.coeff i 5 k * x i * x 5 * x k = a * x 5 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) :=
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [P.symm23]; ring).trans hdiag
    have hd3 : ∑ j ∈ S5, ∑ k ∈ S5, P.coeff 5 j k * x 5 * x j * x k = a * x 5 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) :=
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [P.symm12, P.symm23]; ring).trans hdiag
    simp only [Finset.sum_add_distrib, hz1, hz2, hz3, hz4, hdiag, hd2, hd3]; ring
  have hv := hW _ ⟨0, rfl⟩ (fun i : Fin 6 => if i = 5 then 2 else 0)
  have hw := hW _ ⟨0, rfl⟩ (fun i : Fin 6 => if i = 0 then 2 else 0)
  rw [hPform, hPform] at hv hw
  simp [wreflect, wdot, e6Weight, e6Roots, enRoot, e6Alpha0, Fin.sum_univ_six] at hv hw; norm_num at hv hw
  intro x; rw [hPform, show a = 0 by linarith, show b = 0 by linarith]; ring

/-! ### 6. `A_{n ≥ 2}` Nonzero Invariant Cubic & Complete Weyl-Invariant Cubic Classification -/
private def anCartanWitness (n : ℕ) (_hn : 2 ≤ n) (i : Fin (n + 1)) : ℚ :=
  if i.val = 0 then 1 else if i.val = 1 then 1 else if i.val = 2 then -2 else 0
private lemma an_ge2_cartan_witness (n : ℕ) (hn : 2 ≤ n) :
    (∑ i : Fin (n + 1), anCartanWitness n hn i = 0) ∧
    (∑ i : Fin (n + 1), (anCartanWitness n hn i) ^ 3 = -6) ∧
    (∑ i : Fin (n + 1), (anCartanWitness n hn i) ^ 3 ≠ 0) := by
  let i0 : Fin (n + 1) := ⟨0, by omega⟩; let i1 : Fin (n + 1) := ⟨1, by omega⟩; let i2 : Fin (n + 1) := ⟨2, by omega⟩
  let S : Finset (Fin (n + 1)) := {i0, i1, i2}
  have h01 : i0 ≠ i1 := by intro h; have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
  have h02 : i0 ≠ i2 := by intro h; have hv := congrArg Fin.val h; dsimp [i0, i2] at hv; omega
  have h12 : i1 ≠ i2 := by intro h; have hv := congrArg Fin.val h; dsimp [i1, i2] at hv; omega
  have hzero : ∀ x : Fin (n + 1), x ∉ S → anCartanWitness n hn x = 0 := fun x hx => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have h0 : x.val ≠ 0 := fun hv => hx.1 (Fin.ext hv)
    have h1 : x.val ≠ 1 := fun hv => hx.2.1 (Fin.ext hv)
    have h2 : x.val ≠ 2 := fun hv => hx.2.2 (Fin.ext hv)
    simp [anCartanWitness, h0, h1, h2]
  have hTr : ∑ i : Fin (n + 1), anCartanWitness n hn i = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => hzero x hx)]
    simp only [S, Finset.sum_insert (show i0 ∉ ({i1, i2} : Finset _) by simp [h01, h02]),
      Finset.sum_insert (show i1 ∉ ({i2} : Finset _) by simp [h12]), Finset.sum_singleton]
    norm_num [anCartanWitness, i0, i1, i2]
  have hCub : ∑ i : Fin (n + 1), (anCartanWitness n hn i) ^ 3 = -6 := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by rw [hzero x hx]; norm_num)]
    simp only [S, Finset.sum_insert (show i0 ∉ ({i1, i2} : Finset _) by simp [h01, h02]),
      Finset.sum_insert (show i1 ∉ ({i2} : Finset _) by simp [h12]), Finset.sum_singleton]
    norm_num [anCartanWitness, i0, i1, i2]
  exact ⟨hTr, hCub, by rw [hCub]; norm_num⟩
/-- **Theorem E (`an_ge2_has_nonzero_weyl_invariant_cubic`):**
For every `n ≥ 2`, `P(x) = ∑ x_i³` is `W(A_n)`-invariant and equals `-6 ≠ 0` on `anCartanWitness`. -/
theorem an_ge2_has_nonzero_weyl_invariant_cubic (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : HomogCubic (n + 1), (∀ g ∈ anSimples n, ∀ x, P.eval (g x) = P.eval x) ∧
      ∃ x : Fin (n + 1) → ℚ, (∑ j : Fin (n + 1), x j = 0) ∧ P.eval x = -6 ∧ P.eval x ≠ 0 := by
  let P : HomogCubic (n + 1) :=
    { coeff := fun i j k => if i = j ∧ j = k then 1 else 0
      symm12 := fun i j k => by by_cases h1 : i = j <;> by_cases h2 : j = k <;> simp [h1, h2, eq_comm]
      symm23 := fun i j k => by by_cases h1 : i = j <;> by_cases h2 : j = k <;> simp [h1, h2, eq_comm] }
  have heval : ∀ x : Fin (n + 1) → ℚ, P.eval x = ∑ i : Fin (n + 1), x i ^ 3 := fun x => by
    unfold HomogCubic.eval; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hji => Finset.sum_eq_zero fun k _ => by simp [P, Ne.symm hji]) (fun h => absurd (Finset.mem_univ i) h),
      Finset.sum_eq_single i (fun k _ hki => by simp [P, Ne.symm hki]) (fun h => absurd (Finset.mem_univ i) h)]; simp [P]; ring
  refine ⟨P, ?_, anCartanWitness n hn, ?_⟩
  · rintro _ ⟨i, rfl⟩ x
    have hab : (⟨i.1, by omega⟩ : Fin (n + 1)) ≠ ⟨i.1 + 1, by omega⟩ := by simp [Fin.ext_iff]
    rw [reflect_sub_cartanBasisVec hab, heval, heval]
    refine Fintype.sum_equiv (Equiv.swap (⟨i.1, by omega⟩ : Fin (n + 1)) ⟨i.1 + 1, by omega⟩) _ _ fun j => ?_
    unfold swapVec; by_cases h1 : j = ⟨i.1, by omega⟩
    · subst h1; simp
    · by_cases h2 : j = ⟨i.1 + 1, by omega⟩
      · subst h2; simp [hab.symm]
      · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · obtain ⟨htr, hcub, hne⟩ := an_ge2_cartan_witness n hn; rw [heval]; exact ⟨htr, hcub, hne⟩
def HasCubicInv {r : ℕ} (G : Set ((Fin r → ℚ) → (Fin r → ℚ))) : Prop :=
  ∃ P : HomogCubic r, (∀ f ∈ G, ∀ x, P.eval (f x) = P.eval x) ∧ ∃ x, P.eval x ≠ 0
/-- Genuine non-Bool-table Weyl-invariant cubic existence predicate for every simple Lie algebra. -/
def HasNonzeroWeylInvariantCubic : SimpleLieType → Prop
  | .A n _ => ∃ P : HomogCubic (n + 1), (∀ f ∈ anSimples n, ∀ x, P.eval (f x) = P.eval x) ∧ ∃ x : Fin (n + 1) → ℚ, (∑ j, x j = 0) ∧ P.eval x ≠ 0
  | .B n hn => HasCubicInv (bnSimples n (by omega)) | .C n hn => HasCubicInv (cnSimples n (by omega))
  | .D n hn => HasCubicInv (dnSimples n (by omega)) | .G2 => HasCubicInv g2Simples
  | .F4 => HasCubicInv f4Simples | .E6 => HasCubicInv e6Simples
  | .E7 => HasCubicInv e7Simples | .E8 => HasCubicInv e8Simples
private lemma not_hasCubicInv_of_genBy_neg {r : ℕ} {G : Set ((Fin r → ℚ) → (Fin r → ℚ))}
    (hneg : GenBy G (fun x => -x)) : ¬ HasCubicInv G := by
  rintro ⟨P, hW, x, hne⟩; exact hne (homogCubic_vanishes_of_neg_invariant P (homogCubic_eval_invariant_of_genBy P hW hneg) x)
/-- **Complete Weyl-Invariant Cubic Anomaly Classification:**
Across all Killing–Cartan simple Lie algebras, a nonzero Weyl-invariant homogeneous cubic
polynomial on the Cartan subalgebra exists **iff** `g = A_n` with `n ≥ 2` (`SU(N ≥ 3)`). -/
theorem weyl_invariant_cubic_classification (g : SimpleLieType) :
    HasNonzeroWeylInvariantCubic g ↔ ∃ (n : ℕ) (hn : 1 ≤ n), g = .A n hn ∧ 2 ≤ n := by
  have hB := weyl_contains_neg_one_for_A1_Bn_Cn_D2k_G2_F4_E7_E8
  cases g with
  | A n hn =>
    constructor
    · rintro ⟨P, hW, x, htr, hne⟩
      by_cases h2 : 2 ≤ n
      · exact ⟨n, hn, rfl, h2⟩
      · have hn1 : n = 1 := by omega
        subst hn1; rcases hB.1 with ⟨f, hf, hneg⟩
        have h1 := homogCubic_eval_invariant_of_genBy P hW hf x
        rw [hneg x (by simpa [Fin.sum_univ_two] using htr)] at h1; exact absurd (P.eval_eq_zero_of_neg_eq h1) hne
    · rintro ⟨m, _, hEq, h2⟩; cases hEq
      obtain ⟨P, hW, x, htr, _, hne⟩ := an_ge2_has_nonzero_weyl_invariant_cubic n h2; exact ⟨P, hW, x, htr, hne⟩
  | B n hn => exact ⟨fun h => absurd h (not_hasCubicInv_of_genBy_neg (hB.2.1 n (by omega))), by rintro ⟨_, _, h, _⟩; cases h⟩
  | C n hn => exact ⟨fun h => absurd h (not_hasCubicInv_of_genBy_neg (hB.2.2.1 n (by omega))), by rintro ⟨_, _, h, _⟩; cases h⟩
  | D n hn => exact ⟨by rintro ⟨P, hW, x, hne⟩; exact absurd (weyl_Dm_invariant_cubic_eq_zero_of_ge_four hn P hW x) hne, by rintro ⟨_, _, h, _⟩; cases h⟩
  | G2 => exact ⟨fun h => absurd h (not_hasCubicInv_of_genBy_neg hB.2.2.2.2.1), by rintro ⟨_, _, h, _⟩; cases h⟩
  | F4 => exact ⟨fun h => absurd h (not_hasCubicInv_of_genBy_neg hB.2.2.2.2.2.1), by rintro ⟨_, _, h, _⟩; cases h⟩
  | E6 => exact ⟨by rintro ⟨P, hW, x, hne⟩; exact absurd (weyl_E6_invariant_cubic_eq_zero P hW x) hne, by rintro ⟨_, _, h, _⟩; cases h⟩
  | E7 => exact ⟨fun h => absurd h (not_hasCubicInv_of_genBy_neg hB.2.2.2.2.2.2.1), by rintro ⟨_, _, h, _⟩; cases h⟩
  | E8 => exact ⟨fun h => absurd h (not_hasCubicInv_of_genBy_neg hB.2.2.2.2.2.2.2), by rintro ⟨_, _, h, _⟩; cases h⟩
/-- Bridges the non-Bool-table Weyl-invariant cubic classification back to `SimpleLieType.hasCubicAnomaly`. -/
theorem hasCubicAnomaly_iff_hasNonzeroWeylInvariantCubic (g : SimpleLieType) :
    g.hasCubicAnomaly = true ↔ HasNonzeroWeylInvariantCubic g :=
  (SimpleLieType.only_An_ge2_has_cubic_anomaly g).trans (weyl_invariant_cubic_classification g).symm

end EverythingIsALie.Lie.Anomalies