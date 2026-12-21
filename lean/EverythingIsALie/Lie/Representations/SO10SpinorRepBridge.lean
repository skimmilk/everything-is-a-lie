/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Trace
import EverythingIsALie.Lie.Anomalies.IsKillingChevalleyBridge
import EverythingIsALie.Gauge.StandardModel.CertifiedReductiveEnumerator

/-!
# Concrete `SO(10)` Chiral Weyl Spinor Representation (`16` and `16̄`)

Constructs the 16-dimensional chiral Weyl spinor representations `16` and `16̄` of `so(10, ℂ)` via
`Cl₁₀(ℂ)` on `(Fin 5 → Bool) → ℂ` (`dim = 32`), proving the Clifford relations, chirality `Γ`,
charge conjugation `C`, Lie homomorphisms & `LieModule`, `Module.finrank = 16`, universal quadratic
trace `Tr₁₆(ρ₁₆(X) ρ₁₆(Y)) = 2 Tr₁₀(X Y)`, universal off-Cartan cubic anomaly vanishing
`repSymCubicTraceK ℂ so10Spin16Rep X Y Z = 0`, `SU(5) × U(1)_X` branching `16 = 1_{-5} ⊕ 10_{-1} ⊕ 5̄_{+3}`,
and chirality (non-self-duality and `16 ≇ 16̄`).
-/
namespace EverythingIsALie.Lie.SO10SpinorRepBridge
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra EverythingIsALie.Lie EverythingIsALie.Gauge.CertifiedReductive
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section
private lemma toLin'_mul_end {α : Type} [Fintype α] [DecidableEq α] (A B : Matrix α α ℂ) : Matrix.toLin' (A * B) = Matrix.toLin' A * Matrix.toLin' B := Matrix.toLin'_mul A B
private lemma toLin'_pow_end {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) : ∀ n : ℕ, Matrix.toLin' (A ^ n) = Matrix.toLin' A ^ n
  | 0 => Matrix.toLin'_one
  | n + 1 => by rw [pow_succ, pow_succ, toLin'_mul_end, toLin'_pow_end A n]
private lemma conj_pow {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] (e : U ≃ₗ[ℂ] V) (F : Module.End ℂ U) : ∀ n : ℕ, e.conj (F ^ n) = e.conj F ^ n
  | 0 => LinearMap.ext fun _ => by simp [LinearEquiv.conj_apply]
  | n + 1 => by rw [pow_succ, pow_succ, ← conj_pow e F n]; exact LinearMap.ext fun _ => by simp [LinearEquiv.conj_apply]

/-! ### 1. Fermionic Fock Space, Parity & `Cl₁₀(ℂ)` Gamma Matrices -/

abbrev State := Fin 5 → Bool
def occCount (s : State) : ℕ := ∑ j : Fin 5, if s j then 1 else 0
def stateParity (s : State) : Bool := decide (occCount s % 2 = 1)
abbrev ParityState (p : Bool) := { s : State // stateParity s = p }
abbrev EvenState := ParityState false
abbrev OddState := ParityState true
def flip (j : Fin 5) (s : State) : State := Function.update s j (!s j)
lemma flip_apply_self (j : Fin 5) (s : State) : flip j s j = !s j := by simp [flip]
lemma flip_apply_ne {i j : Fin 5} (h : i ≠ j) (s : State) : flip j s i = s i := by simp [flip, Function.update_of_ne h]
lemma flip_flip (j : Fin 5) (s : State) : flip j (flip j s) = s := by ext i; by_cases h : i = j <;> simp [flip, h]
lemma flip_comm (i j : Fin 5) (s : State) : flip i (flip j s) = flip j (flip i s) := by
  ext k; by_cases h1 : k = i
  · subst h1; by_cases h2 : k = j
    · subst h2; rfl
    · rw [flip_apply_self, flip_apply_ne h2, flip_apply_ne h2, flip_apply_self]
  · by_cases h2 : k = j
    · subst h2; rw [flip_apply_ne h1, flip_apply_self, flip_apply_self, flip_apply_ne h1]
    · rw [flip_apply_ne h1, flip_apply_ne h2, flip_apply_ne h2, flip_apply_ne h1]
lemma eq_flip_iff (j : Fin 5) (s t : State) : t = flip j s ↔ s = flip j t := ⟨fun h => by rw [h, flip_flip], fun h => by rw [h, flip_flip]⟩
lemma occCount_le_five (s : State) : occCount s ≤ 5 := (Finset.sum_le_sum fun j _ => by cases s j <;> simp : occCount s ≤ ∑ _j : Fin 5, 1).trans (by simp)
private lemma sum_flip_step (p : Fin 5 → Prop) [DecidablePred p] (j : Fin 5) (s : State) (hp : p j) :
    (s j = true → (∑ k : Fin 5, if p k ∧ flip j s k = true then 1 else 0) + 1 = ∑ k : Fin 5, if p k ∧ s k = true then 1 else 0) ∧
    (s j = false → (∑ k : Fin 5, if p k ∧ flip j s k = true then 1 else 0) = (∑ k : Fin 5, if p k ∧ s k = true then 1 else 0) + 1) := by
  have hsp : ∀ f : Fin 5 → ℕ, ∑ k : Fin 5, f k = f j + ∑ k ∈ Finset.univ.erase j, f k := fun f => (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)).symm
  have hr : ∑ k ∈ Finset.univ.erase j, (if p k ∧ flip j s k = true then 1 else 0) = ∑ k ∈ Finset.univ.erase j, (if p k ∧ s k = true then 1 else 0) :=
    Finset.sum_congr rfl fun k hk => by rw [flip_apply_ne (Finset.ne_of_mem_erase hk)]
  constructor <;> intro hs <;> rw [hsp, hsp, hr, flip_apply_self, hs] <;> simp [hp] <;> omega
lemma stateParity_flip (j : Fin 5) (s : State) : stateParity (flip j s) = !stateParity s := by
  obtain ⟨hT, hF⟩ := sum_flip_step (fun _ => True) j s trivial
  have heq : ∀ u : State, (∑ k : Fin 5, if True ∧ u k = true then 1 else 0) = occCount u := fun u => by simp [occCount]
  rw [heq, heq] at hT hF; unfold stateParity; cases hs : s j
  · have := hF hs; by_cases hp : occCount s % 2 = 1 <;> simp [hp] <;> omega
  · have := hT hs; by_cases hp : occCount s % 2 = 1 <;> simp [hp] <;> omega
lemma card_state : Fintype.card State = 32 := by simp
private def evenOddEquiv : EvenState ≃ OddState :=
  ⟨fun s => ⟨flip 0 s.1, by rw [stateParity_flip, s.2]; rfl⟩, fun s => ⟨flip 0 s.1, by rw [stateParity_flip, s.2]; rfl⟩,
   fun s => Subtype.ext (flip_flip 0 s.1), fun s => Subtype.ext (flip_flip 0 s.1)⟩
lemma card_evenState : Fintype.card EvenState = 16 := by
  have h1 : Fintype.card EvenState = Fintype.card State - Fintype.card OddState := by simpa [EvenState, OddState, ParityState] using Fintype.card_subtype_compl (fun s : State => stateParity s = true)
  have hle := Fintype.card_subtype_le (fun s : State => stateParity s = true); have heq : Fintype.card EvenState = Fintype.card OddState := Fintype.card_congr evenOddEquiv; have h32 := card_state; omega
lemma card_oddState : Fintype.card OddState = 16 := by rw [← Fintype.card_congr evenOddEquiv, card_evenState]
def jwCount (j : Fin 5) (s : State) : ℕ := ∑ k : Fin 5, if k < j ∧ s k = true then 1 else 0
def jwSign (j : Fin 5) (s : State) : ℂ := (-1 : ℂ) ^ (jwCount j s)
lemma jwSign_mul_self (j : Fin 5) (s : State) : jwSign j s * jwSign j s = 1 := by unfold jwSign; rw [← mul_pow]; norm_num
lemma jwSign_flip_of_ge {i j : Fin 5} (h : j ≤ i) (s : State) : jwSign j (flip i s) = jwSign j s := by
  unfold jwSign jwCount; congr 1; refine Finset.sum_congr rfl fun k _ => ?_; by_cases hki : k = i
  · subst hki; simp [not_lt_of_ge h]
  · rw [flip_apply_ne hki]
lemma jwSign_flip_of_lt {i j : Fin 5} (h : i < j) (s : State) : jwSign j (flip i s) = -jwSign j s := by
  obtain ⟨hT, hF⟩ := sum_flip_step (fun k => k < j) i s h; unfold jwSign jwCount; cases hs : s i
  · rw [hF hs, pow_succ]; ring
  · rw [← hT hs, pow_succ]; ring

def mode (a : Fin 10) : Fin 5 := ⟨a.1 / 2, by omega⟩
def gammaCoeff (a : Fin 10) (s : State) : ℂ := if a.1 % 2 = 0 then jwSign (mode a) s else Complex.I * (if s (mode a) then (1 : ℂ) else -1) * jwSign (mode a) s
def gamma (a : Fin 10) : Matrix State State ℂ := fun s t => if t = flip (mode a) s then gammaCoeff a s else 0
lemma gamma_mul_apply (a b : Fin 10) (s t : State) : (gamma a * gamma b) s t = if t = flip (mode b) (flip (mode a) s) then gammaCoeff a s * gammaCoeff b (flip (mode a) s) else 0 := by
  simp only [Matrix.mul_apply, gamma, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; simp [mul_ite]

theorem gamma_sq (a : Fin 10) : gamma a * gamma a = 1 := by
  ext s t; rw [gamma_mul_apply, flip_flip]; simp only [Matrix.one_apply]; by_cases hst : s = t
  · subst hst; simp only [↓reduceIte, gammaCoeff, jwSign_flip_of_ge (le_refl _), flip_apply_self]; by_cases hmod : a.1 % 2 = 0
    · simp only [hmod, ↓reduceIte]; exact jwSign_mul_self (mode a) s
    · simp only [hmod, ↓reduceIte]; have hsq := jwSign_mul_self (mode a) s
      cases s (mode a) <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> linear_combination -(jwSign (mode a) s * jwSign (mode a) s) * Complex.I_mul_I + hsq
  · simp [hst, Ne.symm hst]
theorem gamma_anticomm_add {a b : Fin 10} (hab : a ≠ b) : gamma a * gamma b + gamma b * gamma a = 0 := by
  ext s t; simp only [Matrix.add_apply, Matrix.zero_apply, gamma_mul_apply, flip_comm (mode a) (mode b) s]; by_cases ht : t = flip (mode b) (flip (mode a) s)
  · simp only [ht, ↓reduceIte, gammaCoeff]; by_cases hm : mode a = mode b
    · have hdiv : a.1 / 2 = b.1 / 2 := congrArg Fin.val hm; have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      rw [← hm, jwSign_flip_of_ge (le_refl _), flip_apply_self]; by_cases ha : a.1 % 2 = 0 <;> by_cases hb : b.1 % 2 = 0
      · omega
      · simp only [ha, hb, ↓reduceIte]; cases s (mode a) <;> simp <;> ring
      · simp only [ha, hb, ↓reduceIte]; cases s (mode a) <;> simp <;> ring
      · omega
    · rw [flip_apply_ne (Ne.symm hm), flip_apply_ne hm]; rcases lt_or_gt_of_ne hm with hlt | hgt
      · rw [jwSign_flip_of_lt hlt, jwSign_flip_of_ge (le_of_lt hlt)]; by_cases ha : a.1 % 2 = 0 <;> by_cases hb : b.1 % 2 = 0 <;> simp only [ha, hb, ↓reduceIte] <;> ring
      · rw [jwSign_flip_of_ge (le_of_lt hgt), jwSign_flip_of_lt hgt]; by_cases ha : a.1 % 2 = 0 <;> by_cases hb : b.1 % 2 = 0 <;> simp only [ha, hb, ↓reduceIte] <;> ring
  · simp [ht]
lemma gamma_anticomm {a b : Fin 10} (hab : a ≠ b) : gamma a * gamma b = -(gamma b * gamma a) := eq_neg_of_add_eq_zero_left (gamma_anticomm_add hab)
theorem clifford_relation (a b : Fin 10) : gamma a * gamma b + gamma b * gamma a = (if a = b then (2 : ℂ) else 0) • (1 : Matrix State State ℂ) := by
  by_cases h : a = b
  · subst h; rw [gamma_sq, if_pos rfl, two_smul]
  · rw [gamma_anticomm_add h, if_neg h, zero_smul]
lemma gamma_swap (a b : Fin 10) : gamma a * gamma b = (if a = b then (2 : ℂ) else 0) • (1 : Matrix State State ℂ) - gamma b * gamma a := eq_sub_of_add_eq (clifford_relation a b)
lemma gamma_flips_parity (a : Fin 10) {s t : State} (h : stateParity s = stateParity t) : gamma a s t = 0 := by
  unfold gamma; split_ifs with ht
  · exfalso; rw [ht, stateParity_flip] at h; cases stateParity s <;> simp at h
  · rfl
def PreservesParity (M : Matrix State State ℂ) : Prop := ∀ s t : State, stateParity s ≠ stateParity t → M s t = 0
lemma gamma_mul_preserves_parity (a b : Fin 10) : PreservesParity (gamma a * gamma b) := fun s t hne => by
  rw [gamma_mul_apply]; split_ifs with ht
  · exfalso; rw [ht, stateParity_flip, stateParity_flip, Bool.not_not] at hne; exact hne rfl
  · rfl
lemma preservesParity_mul {M N : Matrix State State ℂ} (hM : PreservesParity M) (hN : PreservesParity N) : PreservesParity (M * N) := fun s t h => by
  simp only [Matrix.mul_apply]; exact Finset.sum_eq_zero fun u _ => by
    by_cases hu : stateParity s = stateParity u
    · rw [hN u t (hu ▸ h), mul_zero]
    · rw [hM s u hu, zero_mul]
theorem gamma_transpose (a : Fin 10) : (gamma a)ᵀ = if a.1 % 2 = 0 then gamma a else -gamma a := by
  ext s t; simp only [Matrix.transpose_apply]; by_cases hmod : a.1 % 2 = 0
  · simp only [hmod, ↓reduceIte, gamma]; by_cases ht : t = flip (mode a) s
    · subst ht; rw [flip_flip]; simp [gammaCoeff, hmod, jwSign_flip_of_ge (le_refl _)]
    · have hs : s ≠ flip (mode a) t := fun h => ht ((eq_flip_iff _ _ _).mpr h); simp [ht, hs]
  · simp only [hmod, ↓reduceIte, Matrix.neg_apply, gamma]; by_cases ht : t = flip (mode a) s
    · subst ht; rw [flip_flip]; simp only [↓reduceIte, gammaCoeff, hmod, jwSign_flip_of_ge (le_refl _), flip_apply_self]; cases s (mode a) <;> simp
    · have hs : s ≠ flip (mode a) t := fun h => ht ((eq_flip_iff _ _ _).mpr h); simp [ht, hs]

/-! ### 2. Chirality `Γ`, Charge Conjugation `C` & Clifford Trace Calculus -/

def chiralityMat : Matrix State State ℂ := Matrix.diagonal fun s => if stateParity s then -1 else 1
lemma chiralityMat_anticomm_gamma (a : Fin 10) : chiralityMat * gamma a = -(gamma a * chiralityMat) := by
  ext s t; simp only [chiralityMat, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]; by_cases hp : stateParity s = stateParity t
  · rw [gamma_flips_parity a hp]; ring
  · cases hs : stateParity s <;> cases ht : stateParity t <;> simp [hs, ht] at hp ⊢
private lemma gamma_comm_prod_of_not_mem (k : Fin 10) (L : List (Fin 10)) (hk : k ∉ L) :
    gamma k * (L.map gamma).prod = (-1 : ℂ) ^ L.length • ((L.map gamma).prod * gamma k) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    rw [← Matrix.mul_assoc, gamma_anticomm (fun h => hk (by simp [h])), Matrix.neg_mul, Matrix.mul_assoc, ih (fun h => hk (by simp [h]))]; simp [Matrix.mul_assoc, neg_smul, mul_comm]

theorem trace_chirality_mul_prod_eq_zero (L : List (Fin 10)) (heven : Even L.length) (hlt : L.length < 10) :
    Matrix.trace (chiralityMat * (L.map gamma).prod) = 0 := by
  have hex : ∃ k : Fin 10, k ∉ L := by
    by_contra hall; push Not at hall
    have h10 : 10 ≤ L.length := (show (10 : ℕ) = (Finset.univ : Finset (Fin 10)).card by simp).trans_le ((Finset.card_le_card fun k _ => List.mem_toFinset.mpr (hall k)).trans (List.toFinset_card_le L)); omega
  obtain ⟨k, hk⟩ := hex; set P := (L.map gamma).prod
  have hcomm : gamma k * P = P * gamma k := by rw [gamma_comm_prod_of_not_mem k L hk, heven.neg_one_pow, one_smul]
  have hanti : gamma k * chiralityMat = -(chiralityMat * gamma k) := by rw [chiralityMat_anticomm_gamma, neg_neg]
  have htr : Matrix.trace (chiralityMat * P) = -Matrix.trace (chiralityMat * P) := by
    calc Matrix.trace (chiralityMat * P) = Matrix.trace ((gamma k * chiralityMat * P) * gamma k) := by rw [← Matrix.trace_mul_comm (gamma k), ← Matrix.mul_assoc, ← Matrix.mul_assoc, gamma_sq, Matrix.one_mul]
      _ = -Matrix.trace (chiralityMat * P) := by rw [hanti]; simp only [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (gamma k) P, hcomm, Matrix.mul_assoc P, gamma_sq, Matrix.mul_one]
  linear_combination htr / 2

def chargeConj : Matrix State State ℂ := ([0, 2, 4, 6, 8] : List (Fin 10)).map gamma |>.prod
private lemma gamma_prod_sq (L : List (Fin 10)) (hnd : L.Nodup) : (L.map gamma).prod * (L.map gamma).prod = (-1 : ℂ) ^ (L.length * (L.length - 1) / 2) • 1 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    obtain ⟨hant, hndt⟩ := List.nodup_cons.mp hnd; set P := (t.map gamma).prod
    have hcomm : P * gamma a = (-1 : ℂ) ^ t.length • (gamma a * P) := by have h := congrArg (fun M => (-1 : ℂ) ^ t.length • M) (gamma_comm_prod_of_not_mem a t hant); simp only [smul_smul, ← mul_pow, mul_neg_one, neg_neg, one_pow, one_smul] at h; exact h.symm
    have hexp : t.length + t.length * (t.length - 1) / 2 = (t.length + 1) * t.length / 2 := by
      cases hn : t.length with | zero => rfl | succ m => rw [Nat.add_sub_cancel, show (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) by ring, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]; omega
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel]
    calc gamma a * P * (gamma a * P) = (-1 : ℂ) ^ t.length • ((gamma a * gamma a) * (P * P)) := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hcomm]; simp [Matrix.mul_assoc]
      _ = (-1 : ℂ) ^ ((t.length + 1) * t.length / 2) • 1 := by rw [gamma_sq, Matrix.one_mul, ih hndt, smul_smul, ← pow_add, hexp]
theorem chargeConj_sq : chargeConj * chargeConj = 1 := by
  have h := gamma_prod_sq [0, 2, 4, 6, 8] (by decide); change chargeConj * chargeConj = (-1 : ℂ) ^ 10 • 1 at h; rw [h]; norm_num
private lemma gamma_comm_prod_nodup (a : Fin 10) (L : List (Fin 10)) (hnd : L.Nodup) :
    gamma a * (L.map gamma).prod = ((-1 : ℂ) ^ (if a ∈ L then L.length - 1 else L.length)) • ((L.map gamma).prod * gamma a) := by
  induction L with
  | nil => simp
  | cons x t ih =>
    obtain ⟨hxnt, hndt⟩ := List.nodup_cons.mp hnd; simp only [List.map_cons, List.prod_cons, List.mem_cons, List.length_cons]
    by_cases hax : a = x
    · subst hax; rw [if_pos (Or.inl rfl), Nat.add_sub_cancel]
      calc gamma a * (gamma a * (t.map gamma).prod) = gamma a * ((-1 : ℂ) ^ t.length • ((t.map gamma).prod * gamma a)) := by rw [gamma_comm_prod_of_not_mem a t hxnt]
        _ = (-1 : ℂ) ^ t.length • (gamma a * (t.map gamma).prod * gamma a) := by simp [Matrix.mul_assoc]
    · calc gamma a * (gamma x * (t.map gamma).prod) = -(gamma x * (((-1 : ℂ) ^ (if a ∈ t then t.length - 1 else t.length)) • ((t.map gamma).prod * gamma a))) := by rw [← Matrix.mul_assoc, gamma_anticomm hax, Matrix.neg_mul, Matrix.mul_assoc, ih hndt]
        _ = ((-1 : ℂ) ^ (if a = x ∨ a ∈ t then t.length else t.length + 1)) • (gamma x * (t.map gamma).prod * gamma a) := by
            by_cases hat : a ∈ t
            · have htpos : 1 ≤ t.length := List.length_pos_of_mem hat
              have hpow : -((-1 : ℂ) ^ (t.length - 1)) = (-1 : ℂ) ^ t.length := by rw [← mul_neg_one, ← pow_succ, Nat.sub_add_cancel htpos]
              simp only [hax, hat, or_true, ↓reduceIte, Matrix.mul_smul, Matrix.mul_assoc, ← neg_smul, hpow]
            · simp only [hax, hat, or_self, ↓reduceIte, Matrix.mul_smul, Matrix.mul_assoc, ← neg_smul, pow_succ, mul_neg_one]
theorem chargeConj_conj_gamma (a : Fin 10) : chargeConj * gamma a * chargeConj = (gamma a)ᵀ := by
  have hmem : a ∈ ([0, 2, 4, 6, 8] : List (Fin 10)) ↔ a.1 % 2 = 0 := by fin_cases a <;> decide
  have hcomm : gamma a * chargeConj = (if a.1 % 2 = 0 then (1 : ℂ) else -1) • (chargeConj * gamma a) := by
    unfold chargeConj; rw [gamma_comm_prod_nodup a [0, 2, 4, 6, 8] (by decide)]
    by_cases hm : a.1 % 2 = 0 <;> [rw [if_pos (hmem.mpr hm), if_pos hm]; rw [if_neg (mt hmem.mp hm), if_neg hm]] <;> norm_num
  rw [Matrix.mul_assoc, hcomm, gamma_transpose a]; simp only [Matrix.mul_smul, ← Matrix.mul_assoc, chargeConj_sq, Matrix.one_mul]; split_ifs <;> simp

theorem gamma_pair_comm (a b c d : Fin 10) :
    (gamma a * gamma b) * (gamma c * gamma d) - (gamma c * gamma d) * (gamma a * gamma b) =
      (if b = c then (2 : ℂ) else 0) • (gamma a * gamma d) - (if a = c then (2 : ℂ) else 0) • (gamma b * gamma d) +
      (if b = d then (2 : ℂ) else 0) • (gamma c * gamma a) - (if a = d then (2 : ℂ) else 0) • (gamma c * gamma b) := by
  have h1 : gamma a * gamma b * (gamma c * gamma d) = (if b = c then (2 : ℂ) else 0) • (gamma a * gamma d) - gamma a * gamma c * gamma b * gamma d := by rw [Matrix.mul_assoc (gamma a), ← Matrix.mul_assoc (gamma b), gamma_swap b c]; simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have h2 : gamma a * gamma c * gamma b * gamma d = (if a = c then (2 : ℂ) else 0) • (gamma b * gamma d) - gamma c * gamma a * gamma b * gamma d := by rw [gamma_swap a c]; simp [Matrix.sub_mul, Matrix.mul_assoc]
  have h3 : gamma c * gamma a * gamma b * gamma d = (if b = d then (2 : ℂ) else 0) • (gamma c * gamma a) - gamma c * gamma a * gamma d * gamma b := by rw [Matrix.mul_assoc (gamma c * gamma a), gamma_swap b d]; simp [Matrix.mul_sub, Matrix.mul_assoc]
  have h4 : gamma c * gamma a * gamma d * gamma b = (if a = d then (2 : ℂ) else 0) • (gamma c * gamma b) - (gamma c * gamma d) * (gamma a * gamma b) := by rw [Matrix.mul_assoc (gamma c) (gamma a), gamma_swap a d]; simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [h1, h2, h3, h4]; abel
theorem trace_gamma_mul (a b : Fin 10) : Matrix.trace (gamma a * gamma b) = if a = b then 32 else 0 := by
  have h := congrArg Matrix.trace (clifford_relation a b)
  rw [Matrix.trace_add, Matrix.trace_mul_comm (gamma b) (gamma a), Matrix.trace_smul, Matrix.trace_one, card_state, smul_eq_mul] at h; split_ifs at h ⊢ <;> linear_combination h / 2
theorem trace_gamma_mul4 (a b c d : Fin 10) :
    Matrix.trace (gamma a * gamma b * gamma c * gamma d) =
      32 * ((if a = b then (1 : ℂ) else 0) * (if c = d then 1 else 0) - (if a = c then (1 : ℂ) else 0) * (if b = d then 1 else 0) + (if a = d then (1 : ℂ) else 0) * (if b = c then 1 else 0)) := by
  have h1 : gamma a * gamma b * gamma c * gamma d = (if a = b then (2 : ℂ) else 0) • (gamma c * gamma d) - gamma b * gamma a * gamma c * gamma d := by rw [gamma_swap a b]; simp [Matrix.sub_mul, Matrix.mul_assoc]
  have h2 : gamma b * gamma a * gamma c * gamma d = (if a = c then (2 : ℂ) else 0) • (gamma b * gamma d) - gamma b * gamma c * gamma a * gamma d := by rw [Matrix.mul_assoc (gamma b) (gamma a), gamma_swap a c]; simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have h3 : gamma b * gamma c * gamma a * gamma d = (if a = d then (2 : ℂ) else 0) • (gamma b * gamma c) - gamma b * gamma c * gamma d * gamma a := by rw [Matrix.mul_assoc (gamma b * gamma c), gamma_swap a d]; simp [Matrix.mul_sub, Matrix.mul_assoc]
  have htr := congrArg Matrix.trace (by rw [h1, h2, h3] : gamma a * gamma b * gamma c * gamma d = _)
  have hcyc : Matrix.trace (gamma b * gamma c * gamma d * gamma a) = Matrix.trace (gamma a * gamma b * gamma c * gamma d) := by rw [Matrix.trace_mul_comm (gamma b * gamma c * gamma d) (gamma a)]; simp [Matrix.mul_assoc]
  simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, trace_gamma_mul, hcyc] at htr; split_ifs at htr ⊢ <;> linear_combination htr / 2

/-! ### 3. Concrete `so(10, ℂ)` and Chiral Spinor Representations `16`, `16̄` -/

def so10Lie : LieSubalgebra ℂ (Matrix (Fin 10) (Fin 10) ℂ) where
  carrier := { X | Xᵀ = -X }
  add_mem' {A B} hA hB := by change Aᵀ = -A at hA; change Bᵀ = -B at hB; change (A + B)ᵀ = -(A + B); rw [Matrix.transpose_add, hA, hB, neg_add]
  zero_mem' := by simp
  smul_mem' c {A} hA := by change Aᵀ = -A at hA; change (c • A)ᵀ = -(c • A); rw [Matrix.transpose_smul, hA, smul_neg]
  lie_mem' {A B} hA hB := by change Aᵀ = -A at hA; change Bᵀ = -B at hB; change (A * B - B * A)ᵀ = -(A * B - B * A); rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hA, hB]; simp [neg_sub]
lemma so10Lie_entry_swap (X : so10Lie) (a b : Fin 10) : X.1 b a = -X.1 a b := by have := congrFun (congrFun X.2 a) b; simpa using this
lemma so10Lie_diag (X : so10Lie) (a : Fin 10) : X.1 a a = 0 := by have h := so10Lie_entry_swap X a a; linear_combination h / 2

def rho32Mat (X : so10Lie) : Matrix State State ℂ := (4 : ℂ)⁻¹ • ∑ a : Fin 10, ∑ b : Fin 10, X.1 a b • (gamma a * gamma b)
lemma rho32Mat_preserves_parity (X : so10Lie) : PreservesParity (rho32Mat X) := fun s t h => by
  simp only [rho32Mat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]; rw [Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw [gamma_mul_preserves_parity a b s t h, mul_zero], mul_zero]
lemma rho32Mat_add (X Y : so10Lie) : rho32Mat (X + Y) = rho32Mat X + rho32Mat Y := by
  simp only [rho32Mat, ← smul_add, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by change (X.1 a b + Y.1 a b) • _ = _; rw [add_smul]
lemma rho32Mat_smul (c : ℂ) (X : so10Lie) : rho32Mat (c • X) = c • rho32Mat X := by
  simp only [rho32Mat, Finset.smul_sum, smul_smul]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by change ((4 : ℂ)⁻¹ * (c * X.1 a b)) • _ = _; congr 1; ring
private lemma rho32Mat_mul_expand (P Q : so10Lie) :
    rho32Mat P * rho32Mat Q = ((4 : ℂ)⁻¹ * (4 : ℂ)⁻¹) • ∑ a, ∑ b, ∑ c, ∑ d, (P.1 a b * Q.1 c d) • ((gamma a * gamma b) * (gamma c * gamma d)) := by
  unfold rho32Mat; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
private lemma sum4_swap {M : Type} [AddCommMonoid M] (f : Fin 10 → Fin 10 → Fin 10 → Fin 10 → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc _ = ∑ p : Fin 10 × Fin 10, ∑ q : Fin 10 × Fin 10, f p.1 p.2 q.1 q.2 := by simp [Fintype.sum_prod_type]
    _ = ∑ q : Fin 10 × Fin 10, ∑ p : Fin 10 × Fin 10, f p.1 p.2 q.1 q.2 := Finset.sum_comm
    _ = _ := by simp [Fintype.sum_prod_type]
private lemma sum4_contract (P Q : Matrix (Fin 10) (Fin 10) ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, (P a b * Q c d * if b = c then (2 : ℂ) else 0) • (gamma a * gamma d)) = (2 : ℂ) • ∑ a, ∑ d, (P * Q) a d • (gamma a * gamma d) := by
  have hi : ∀ a b : Fin 10, (∑ c, ∑ d, (P a b * Q c d * if b = c then (2 : ℂ) else 0) • (gamma a * gamma d)) = ∑ d, (2 * (P a b * Q b d)) • (gamma a * gamma d) := fun a b => by
    simp_rw [mul_ite, mul_zero, ite_smul, zero_smul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; congr 1; ring
  simp_rw [hi]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [smul_smul]

theorem rho32Mat_lie (X Y : so10Lie) : rho32Mat ⁅X, Y⁆ = rho32Mat X * rho32Mat Y - rho32Mat Y * rho32Mat X := by
  rw [rho32Mat_mul_expand X Y, rho32Mat_mul_expand Y X, ← smul_sub, sum4_swap (fun a b c d => (Y.1 a b * X.1 c d) • ((gamma a * gamma b) * (gamma c * gamma d)))]
  have hsub : (∑ a, ∑ b, ∑ c, ∑ d, (X.1 a b * Y.1 c d) • ((gamma a * gamma b) * (gamma c * gamma d))) - (∑ a, ∑ b, ∑ c, ∑ d, (Y.1 c d * X.1 a b) • ((gamma c * gamma d) * (gamma a * gamma b))) =
      ∑ a, ∑ b, ∑ c, ∑ d, (X.1 a b * Y.1 c d) • ((gamma a * gamma b) * (gamma c * gamma d) - (gamma c * gamma d) * (gamma a * gamma b)) := by
    simp only [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [mul_comm (Y.1 c d), ← smul_sub]
  rw [hsub]; simp only [gamma_pair_comm, smul_sub, smul_add, smul_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hS1 := sum4_contract X.1 Y.1
  have hS2 : (∑ a, ∑ b, ∑ c, ∑ d, (X.1 a b * Y.1 c d * if a = c then (2 : ℂ) else 0) • (gamma b * gamma d)) = (-2 : ℂ) • ∑ b, ∑ d, (X.1 * Y.1) b d • (gamma b * gamma d) := by
    rw [Finset.sum_comm, show (∑ b, ∑ a, ∑ c, ∑ d, (X.1 a b * Y.1 c d * if a = c then (2 : ℂ) else 0) • (gamma b * gamma d)) = ∑ b, ∑ a, ∑ c, ∑ d, ((-X.1) b a * Y.1 c d * if a = c then (2 : ℂ) else 0) • (gamma b * gamma d) from
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by change (X.1 a b * Y.1 c d * _) • _ = ((-X.1 b a) * Y.1 c d * _) • _; rw [so10Lie_entry_swap X b a], sum4_contract (-X.1) Y.1]
    simp only [Matrix.neg_mul, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib, smul_neg]
  have hS3 : (∑ a, ∑ b, ∑ c, ∑ d, (X.1 a b * Y.1 c d * if b = d then (2 : ℂ) else 0) • (gamma c * gamma a)) = (-2 : ℂ) • ∑ c, ∑ a, (Y.1 * X.1) c a • (gamma c * gamma a) := by
    rw [sum4_swap, show (∑ c, ∑ d, ∑ a, ∑ b, (X.1 a b * Y.1 c d * if b = d then (2 : ℂ) else 0) • (gamma c * gamma a)) = ∑ c, ∑ d, ∑ b, ∑ a, (Y.1 c d * (-X.1) b a * if d = b then (2 : ℂ) else 0) • (gamma c * gamma a) from
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
          by_cases hbd : b = d
          · subst hbd; change (X.1 a b * Y.1 c b * _) • _ = (Y.1 c b * (-X.1 b a) * _) • _; rw [so10Lie_entry_swap X a b]; simp only [↓reduceIte]; congr 1; ring
          · simp [hbd, Ne.symm hbd], sum4_contract Y.1 (-X.1)]
    simp only [Matrix.mul_neg, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib, smul_neg]
  have hS4 : (∑ a, ∑ b, ∑ c, ∑ d, (X.1 a b * Y.1 c d * if a = d then (2 : ℂ) else 0) • (gamma c * gamma b)) = (2 : ℂ) • ∑ c, ∑ b, (Y.1 * X.1) c b • (gamma c * gamma b) := by
    rw [sum4_swap, show (∑ c, ∑ d, ∑ a, ∑ b, (X.1 a b * Y.1 c d * if a = d then (2 : ℂ) else 0) • (gamma c * gamma b)) = ∑ c, ∑ d, ∑ a, ∑ b, (Y.1 c d * X.1 a b * if d = a then (2 : ℂ) else 0) • (gamma c * gamma b) from
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        by_cases had : a = d
        · subst had; simp only [↓reduceIte]; congr 1; ring
        · simp [had, Ne.symm had], sum4_contract Y.1 X.1]
  rw [hS1, hS2, hS3, hS4]; set A := ∑ a : Fin 10, ∑ d : Fin 10, (X.1 * Y.1) a d • (gamma a * gamma d); set B := ∑ c : Fin 10, ∑ a : Fin 10, (Y.1 * X.1) c a • (gamma c * gamma a)
  have hbr : rho32Mat ⁅X, Y⁆ = (4 : ℂ)⁻¹ • (A - B) := by unfold rho32Mat; congr 1; simp only [A, B, ← Finset.sum_sub_distrib, ← sub_smul]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl
  rw [hbr]; ext s t; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem chargeConj_conj_rho32Mat (X : so10Lie) : chargeConj * rho32Mat X * chargeConj = -(rho32Mat X)ᵀ := by
  unfold rho32Mat; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul, ← smul_neg]; congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_sum, Matrix.transpose_smul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hpair : chargeConj * (gamma b * gamma a) * chargeConj = (gamma a * gamma b)ᵀ := by
    calc chargeConj * (gamma b * gamma a) * chargeConj = (chargeConj * gamma b * chargeConj) * (chargeConj * gamma a * chargeConj) := by simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc chargeConj chargeConj, chargeConj_sq, Matrix.one_mul]
      _ = (gamma a * gamma b)ᵀ := by rw [chargeConj_conj_gamma, chargeConj_conj_gamma, ← Matrix.transpose_mul]
  rw [hpair, so10Lie_entry_swap X a b, neg_smul]

def parityBlock (p : Bool) (M : Matrix State State ℂ) : Matrix (ParityState p) (ParityState p) ℂ := fun s t => M s.1 t.1
abbrev evenBlock := parityBlock false
abbrev oddBlock := parityBlock true
lemma parityBlock_mul (p : Bool) {M N : Matrix State State ℂ} (hM : PreservesParity M) : parityBlock p (M * N) = parityBlock p M * parityBlock p N := by
  ext ⟨s, hs⟩ ⟨t, ht⟩; simp only [parityBlock, Matrix.mul_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter fun u : State => stateParity u = p) (fun _ => by simp) (fun u => M s u * N u t), Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ => by by_cases hu : stateParity u = p
                                           · simp [hu]
                                           · simp [hu, hM s u (by rw [hs]; exact Ne.symm hu)]
theorem trace_even_odd_split (M : Matrix State State ℂ) :
    Matrix.trace (evenBlock M) = (Matrix.trace M + Matrix.trace (chiralityMat * M)) / 2 ∧ Matrix.trace (oddBlock M) = (Matrix.trace M - Matrix.trace (chiralityMat * M)) / 2 := by
  have hE0 : ∑ s ∈ Finset.univ.filter (fun s : State => stateParity s = false), M s s = Matrix.trace (evenBlock M) := Finset.sum_subtype _ (fun _ => by simp) (fun s => M s s)
  have hO0 : ∑ s ∈ Finset.univ.filter (fun s : State => ¬ stateParity s = false), M s s = Matrix.trace (oddBlock M) := by
    rw [show Finset.univ.filter (fun s : State => ¬ stateParity s = false) = Finset.univ.filter (fun s : State => stateParity s = true) from by ext s; simp]
    exact Finset.sum_subtype _ (fun _ => by simp) (fun s => M s s)
  have h1 : Matrix.trace M = Matrix.trace (evenBlock M) + Matrix.trace (oddBlock M) := by change ∑ s : State, M s s = _; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : State => stateParity s = false), hE0, hO0]
  have h2 : Matrix.trace (chiralityMat * M) = Matrix.trace (evenBlock M) - Matrix.trace (oddBlock M) := by
    rw [show Matrix.trace (chiralityMat * M) = ∑ s : State, (if stateParity s then (-1 : ℂ) else 1) * M s s by simp [Matrix.trace, chiralityMat, Matrix.diagonal_mul],
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : State => stateParity s = false), ← hE0, ← hO0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun s hs => by simp [(Finset.mem_filter.mp hs).2]
    · exact Finset.sum_congr rfl fun s hs => by
        have h : stateParity s = true := by simpa using (Finset.mem_filter.mp hs).2
        simp [h]
  exact ⟨by linear_combination -(h1 + h2) / 2, by linear_combination -(h1 - h2) / 2⟩

def so10ChiralHom (p : Bool) : so10Lie →ₗ⁅ℂ⁆ Matrix (ParityState p) (ParityState p) ℂ where
  toFun X := parityBlock p (rho32Mat X)
  map_add' _ _ := by ext s t; simp [parityBlock, rho32Mat_add]
  map_smul' _ _ := by ext s t; simp [parityBlock, rho32Mat_smul]
  map_lie' {X Y} := by change parityBlock p (rho32Mat ⁅X, Y⁆) = parityBlock p (rho32Mat X) * parityBlock p (rho32Mat Y) - parityBlock p (rho32Mat Y) * parityBlock p (rho32Mat X); rw [rho32Mat_lie, ← parityBlock_mul p (rho32Mat_preserves_parity X), ← parityBlock_mul p (rho32Mat_preserves_parity Y)]; rfl
def so10ChiralRep (p : Bool) : so10Lie →ₗ⁅ℂ⁆ Module.End ℂ (ParityState p → ℂ) where
  toFun X := Matrix.toLin' (so10ChiralHom p X)
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul]
  map_lie' {X Y} := by change Matrix.toLin' (so10ChiralHom p ⁅X, Y⁆) = Matrix.toLin' (so10ChiralHom p X) * Matrix.toLin' (so10ChiralHom p Y) - Matrix.toLin' (so10ChiralHom p Y) * Matrix.toLin' (so10ChiralHom p X); rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, toLin'_mul_end, toLin'_mul_end]
abbrev so10Spin16Hom := so10ChiralHom false
abbrev so10Spin16Rep := so10ChiralRep false
abbrev so10Spin16BarRep := so10ChiralRep true
instance instBracketSO10Spin16 : Bracket so10Lie (EvenState → ℂ) := ⟨fun X v => so10Spin16Rep X v⟩
instance instLieRingModuleSO10Spin16 : LieRingModule so10Lie (EvenState → ℂ) where
  add_lie X Y v := by change so10Spin16Rep (X + Y) v = so10Spin16Rep X v + so10Spin16Rep Y v; rw [map_add]; rfl
  lie_add X v w := by change so10Spin16Rep X (v + w) = so10Spin16Rep X v + so10Spin16Rep X w; rw [map_add]
  leibniz_lie X Y v := by change so10Spin16Rep X (so10Spin16Rep Y v) = so10Spin16Rep ⁅X, Y⁆ v + so10Spin16Rep Y (so10Spin16Rep X v); rw [LieHom.map_lie]; simp [LieRing.of_associative_ring_bracket]
instance instLieModuleSO10Spin16 : LieModule ℂ so10Lie (EvenState → ℂ) where
  smul_lie c X v := by change so10Spin16Rep (c • X) v = c • so10Spin16Rep X v; rw [map_smul]; rfl
  lie_smul c X v := by change so10Spin16Rep X (c • v) = c • so10Spin16Rep X v; rw [map_smul]

/-! ### 4. Dimension, Universal Quadratic Trace & Off-Cartan Cubic Vanishing -/

theorem finrank_so10Spin16 : Module.finrank ℂ (EvenState → ℂ) = 16 := by rw [Module.finrank_fintype_fun_eq_card, card_evenState]
theorem finrank_so10Spin16Bar : Module.finrank ℂ (OddState → ℂ) = 16 := by rw [Module.finrank_fintype_fun_eq_card, card_oddState]
private lemma trace_chirality_mul_rho32_mul2 (X Y : so10Lie) : Matrix.trace (chiralityMat * (rho32Mat X * rho32Mat Y)) = 0 := by
  simp only [rho32Mat, Matrix.smul_mul, Matrix.mul_smul, Finset.mul_sum, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  have h0 : ∀ a b c d : Fin 10, Matrix.trace (chiralityMat * (gamma a * gamma b * (gamma c * gamma d))) = 0 := fun a b c d => by simpa [Matrix.mul_assoc] using trace_chirality_mul_prod_eq_zero [a, b, c, d] ⟨2, rfl⟩ (by simp)
  simp [h0]
private lemma trace_chirality_mul_rho32_mul3 (X Y Z : so10Lie) : Matrix.trace (chiralityMat * (rho32Mat X * rho32Mat Y * rho32Mat Z)) = 0 := by
  simp only [rho32Mat, Matrix.smul_mul, Matrix.mul_smul, Finset.mul_sum, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  have h0 : ∀ a b c d e f : Fin 10, Matrix.trace (chiralityMat * (gamma a * gamma b * (gamma c * gamma d) * (gamma e * gamma f))) = 0 := fun a b c d e f => by simpa [Matrix.mul_assoc] using trace_chirality_mul_prod_eq_zero [a, b, c, d, e, f] ⟨3, rfl⟩ (by simp)
  simp [h0]

theorem rho32Mat_quadTrace (X Y : so10Lie) : Matrix.trace (rho32Mat X * rho32Mat Y) = 4 * Matrix.trace (X.1 * Y.1) := by
  rw [rho32Mat_mul_expand X Y]; simp only [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, ← Matrix.mul_assoc, trace_gamma_mul4]
  have hcd : ∀ a b : Fin 10, (∑ c : Fin 10, ∑ d : Fin 10, (X.1 a b * Y.1 c d) * (32 * ((if a = b then (1 : ℂ) else 0) * (if c = d then 1 else 0) -
      (if a = c then (1 : ℂ) else 0) * (if b = d then 1 else 0) + (if a = d then (1 : ℂ) else 0) * (if b = c then 1 else 0)))) = 64 * (X.1 a b * Y.1 b a) := fun a b => by
    have h1 : ∑ c : Fin 10, ∑ d : Fin 10, Y.1 c d * ((if a = b then (1 : ℂ) else 0) * (if c = d then 1 else 0)) = 0 := by simp [mul_ite, Finset.sum_ite_eq, so10Lie_diag]
    have h2 : ∑ c : Fin 10, ∑ d : Fin 10, Y.1 c d * ((if a = c then (1 : ℂ) else 0) * (if b = d then 1 else 0)) = -Y.1 b a := by simp [mul_ite, Finset.sum_ite_eq, so10Lie_entry_swap Y b a]
    have h3 : ∑ c : Fin 10, ∑ d : Fin 10, Y.1 c d * ((if a = d then (1 : ℂ) else 0) * (if b = c then 1 else 0)) = Y.1 b a := by simp [mul_ite, Finset.sum_ite_eq]
    have hre : ∀ c d : Fin 10, (X.1 a b * Y.1 c d) * (32 * ((if a = b then (1 : ℂ) else 0) * (if c = d then 1 else 0) -
        (if a = c then (1 : ℂ) else 0) * (if b = d then 1 else 0) + (if a = d then (1 : ℂ) else 0) * (if b = c then 1 else 0))) =
        (32 * X.1 a b) * (Y.1 c d * ((if a = b then (1 : ℂ) else 0) * (if c = d then 1 else 0)) - Y.1 c d * ((if a = c then (1 : ℂ) else 0) * (if b = d then 1 else 0)) + Y.1 c d * ((if a = d then (1 : ℂ) else 0) * (if b = c then 1 else 0))) := fun _ _ => by ring
    simp_rw [hre, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3]; ring
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hcd a b]
  have htr : ∑ a : Fin 10, ∑ b : Fin 10, 64 * (X.1 a b * Y.1 b a) = 64 * Matrix.trace (X.1 * Y.1) := by rw [Matrix.trace, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
  rw [htr]; ring

private lemma so10Chiral_quadTrace (p : Bool) (X Y : so10Lie) : LinearMap.trace ℂ (ParityState p → ℂ) (so10ChiralRep p X * so10ChiralRep p Y) = 2 * Matrix.trace (X.1 * Y.1) := by
  change LinearMap.trace ℂ (ParityState p → ℂ) (Matrix.toLin' (so10ChiralHom p X) * Matrix.toLin' (so10ChiralHom p Y)) = _
  rw [← toLin'_mul_end, Matrix.trace_toLin'_eq]; change Matrix.trace (parityBlock p (rho32Mat X) * parityBlock p (rho32Mat Y)) = _
  rw [← parityBlock_mul p (rho32Mat_preserves_parity X)]; cases p
  · rw [(trace_even_odd_split _).1, rho32Mat_quadTrace, trace_chirality_mul_rho32_mul2]; ring
  · rw [(trace_even_odd_split _).2, rho32Mat_quadTrace, trace_chirality_mul_rho32_mul2]; ring
theorem so10Spin16_quadTrace (X Y : so10Lie) : LinearMap.trace ℂ (EvenState → ℂ) (so10Spin16Rep X * so10Spin16Rep Y) = 2 * Matrix.trace (X.1 * Y.1) := so10Chiral_quadTrace false X Y
theorem so10Spin16Bar_quadTrace (X Y : so10Lie) : LinearMap.trace ℂ (OddState → ℂ) (so10Spin16BarRep X * so10Spin16BarRep Y) = 2 * Matrix.trace (X.1 * Y.1) := so10Chiral_quadTrace true X Y

private lemma rho32Mat_sym_cubic_trace_eq_zero (X Y Z : so10Lie) : Matrix.trace (rho32Mat X * rho32Mat Y * rho32Mat Z + rho32Mat Y * rho32Mat X * rho32Mat Z) = 0 := by
  have hcc : Matrix.trace (rho32Mat X * rho32Mat Y * rho32Mat Z) = -Matrix.trace (rho32Mat Y * rho32Mat X * rho32Mat Z) := by
    calc Matrix.trace (rho32Mat X * rho32Mat Y * rho32Mat Z) = Matrix.trace (chargeConj * (rho32Mat X * rho32Mat Y * rho32Mat Z) * chargeConj) := by rw [← Matrix.trace_mul_comm chargeConj, ← Matrix.mul_assoc, chargeConj_sq, Matrix.one_mul]
      _ = Matrix.trace ((chargeConj * rho32Mat X * chargeConj) * (chargeConj * rho32Mat Y * chargeConj) * (chargeConj * rho32Mat Z * chargeConj)) := by
            congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc chargeConj chargeConj, chargeConj_sq, Matrix.one_mul, ← Matrix.mul_assoc chargeConj chargeConj, chargeConj_sq, Matrix.one_mul]
      _ = -Matrix.trace ((rho32Mat Z * rho32Mat Y * rho32Mat X)ᵀ) := by rw [chargeConj_conj_rho32Mat, chargeConj_conj_rho32Mat, chargeConj_conj_rho32Mat, neg_mul_neg, Matrix.mul_neg, Matrix.trace_neg, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = -Matrix.trace (rho32Mat Y * rho32Mat X * rho32Mat Z) := by rw [Matrix.trace_transpose, Matrix.mul_assoc, Matrix.trace_mul_comm (rho32Mat Z)]
  rw [Matrix.trace_add, hcc, neg_add_cancel]
private lemma so10Chiral_cubicTrace_eq_zero (p : Bool) (X Y Z : so10Lie) : repSymCubicTraceK ℂ (so10ChiralRep p) X Y Z = 0 := by
  change LinearMap.trace ℂ (ParityState p → ℂ) (Matrix.toLin' (so10ChiralHom p X) * Matrix.toLin' (so10ChiralHom p Y) * Matrix.toLin' (so10ChiralHom p Z) + Matrix.toLin' (so10ChiralHom p Y) * Matrix.toLin' (so10ChiralHom p X) * Matrix.toLin' (so10ChiralHom p Z)) = 0
  rw [← toLin'_mul_end, ← toLin'_mul_end, ← toLin'_mul_end, ← toLin'_mul_end, ← map_add, Matrix.trace_toLin'_eq]
  change Matrix.trace (parityBlock p (rho32Mat X) * parityBlock p (rho32Mat Y) * parityBlock p (rho32Mat Z) + parityBlock p (rho32Mat Y) * parityBlock p (rho32Mat X) * parityBlock p (rho32Mat Z)) = 0
  rw [← parityBlock_mul p (rho32Mat_preserves_parity X), ← parityBlock_mul p (rho32Mat_preserves_parity Y), ← parityBlock_mul p (preservesParity_mul (rho32Mat_preserves_parity X) (rho32Mat_preserves_parity Y)), ← parityBlock_mul p (preservesParity_mul (rho32Mat_preserves_parity Y) (rho32Mat_preserves_parity X))]
  change Matrix.trace (parityBlock p (rho32Mat X * rho32Mat Y * rho32Mat Z + rho32Mat Y * rho32Mat X * rho32Mat Z)) = 0; cases p
  · rw [(trace_even_odd_split _).1, rho32Mat_sym_cubic_trace_eq_zero, Matrix.mul_add, Matrix.trace_add, trace_chirality_mul_rho32_mul3, trace_chirality_mul_rho32_mul3]; norm_num
  · rw [(trace_even_odd_split _).2, rho32Mat_sym_cubic_trace_eq_zero, Matrix.mul_add, Matrix.trace_add, trace_chirality_mul_rho32_mul3, trace_chirality_mul_rho32_mul3]; norm_num
theorem so10Spin16_cubicTrace_eq_zero (X Y Z : so10Lie) : repSymCubicTraceK ℂ so10Spin16Rep X Y Z = 0 := so10Chiral_cubicTrace_eq_zero false X Y Z
theorem so10Spin16Bar_cubicTrace_eq_zero (X Y Z : so10Lie) : repSymCubicTraceK ℂ so10Spin16BarRep X Y Z = 0 := so10Chiral_cubicTrace_eq_zero true X Y Z
theorem so10Spin16_bridge_master (X Y Z : so10Lie) :
    (Module.finrank ℂ (EvenState → ℂ) : ℚ) = repDim (.so 10) hwSO10Spinor ∧
    LinearMap.trace ℂ (EvenState → ℂ) (so10Spin16Rep X * so10Spin16Rep Y) = (repDynkinIndex (.so 10) hwSO10Spinor : ℂ) * Matrix.trace (X.1 * Y.1) ∧
    repSymCubicTraceK ℂ so10Spin16Rep X Y Z = (repCubicAnomaly (.so 10) hwSO10Spinor : ℂ) :=
  ⟨by rw [finrank_so10Spin16, exceptional_and_so10_dims.2.1]; norm_num, by rw [so10Spin16_quadTrace, so10_and_g2_dynkin.2.1]; norm_num, by rw [so10Spin16_cubicTrace_eq_zero]; simp [repCubicAnomaly]⟩

/-! ### 5. `SU(5) × U(1)_X ⊂ SO(10)` Branching, Non-Vacuity & Chirality -/

private def evenIdx (k : Fin 5) : Fin 10 := ⟨2 * k.1, by omega⟩
private def oddIdx (k : Fin 5) : Fin 10 := ⟨2 * k.1 + 1, by omega⟩
private lemma mode_evenIdx (k : Fin 5) : mode (evenIdx k) = k := Fin.ext (by dsimp [mode, evenIdx]; omega)
private lemma mode_oddIdx (k : Fin 5) : mode (oddIdx k) = k := Fin.ext (by dsimp [mode, oddIdx]; omega)
private lemma mod_evenIdx (k : Fin 5) : (evenIdx k).1 % 2 = 0 := by dsimp [evenIdx]; omega
private lemma mod_oddIdx (k : Fin 5) : (oddIdx k).1 % 2 = 1 := by dsimp [oddIdx]; omega
private def fin10Equiv : Fin 5 × Fin 2 ≃ Fin 10 :=
  ⟨fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩, fun a => (⟨a.1 / 2, by omega⟩, ⟨a.1 % 2, by omega⟩), fun p => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)), fun a => Fin.ext (by dsimp; omega)⟩
private lemma sum_fin10_pairs (f : Fin 10 → ℂ) : ∑ c : Fin 10, f c = ∑ k : Fin 5, (f (evenIdx k) + f (oddIdx k)) := by
  rw [← Equiv.sum_comp fin10Equiv, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun k _ => by simp [Fin.sum_univ_two, fin10Equiv, evenIdx, oddIdx]

theorem exists_so10Spin16_quadTrace_ne_zero : ∃ X : so10Lie, Matrix.trace (X.1 * X.1) = -2 ∧ LinearMap.trace ℂ (EvenState → ℂ) (so10Spin16Rep X * so10Spin16Rep X) = -4 := by
  let E01 : Matrix (Fin 10) (Fin 10) ℂ := fun a b => if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0
  let X : so10Lie := ⟨E01, by ext a b; change E01 b a = -(E01 a b); simp only [E01]; split_ifs <;> simp_all⟩
  have htr : Matrix.trace (X.1 * X.1) = -2 := by
    change ∑ a : Fin 10, ∑ b : Fin 10, E01 a b * E01 b a = -2
    have hdiag : ∀ a : Fin 10, ∑ b : Fin 10, E01 a b * E01 b a = (if a = 0 then (-1 : ℂ) else 0) + (if a = 1 then -1 else 0) := fun a => by rw [sum_fin10_pairs]; simp only [Fin.sum_univ_five, E01, evenIdx, oddIdx]; fin_cases a <;> norm_num
    simp_rw [hdiag]; simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
  exact ⟨X, htr, by rw [so10Spin16_quadTrace, htr]; norm_num⟩

def gl5Mat (A : Matrix (Fin 5) (Fin 5) ℂ) : Matrix (Fin 10) (Fin 10) ℂ := fun a b =>
  if a.1 % 2 = b.1 % 2 then (2 : ℂ)⁻¹ * (A (mode a) (mode b) - A (mode b) (mode a)) else (if a.1 % 2 = 0 then (1 : ℂ) else -1) * (2 : ℂ)⁻¹ * Complex.I * (A (mode a) (mode b) + A (mode b) (mode a))
private lemma gl5Mat_skew (A : Matrix (Fin 5) (Fin 5) ℂ) : (gl5Mat A)ᵀ = -gl5Mat A := by
  ext a b; simp only [Matrix.transpose_apply, Matrix.neg_apply, gl5Mat]
  have hc : (a.1 % 2 = 0 ∧ b.1 % 2 = 0) ∨ (a.1 % 2 = 0 ∧ b.1 % 2 = 1) ∨ (a.1 % 2 = 1 ∧ b.1 % 2 = 0) ∨ (a.1 % 2 = 1 ∧ b.1 % 2 = 1) := by omega
  rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb] <;> ring
private lemma gl5Mat_mul_apply (A B : Matrix (Fin 5) (Fin 5) ℂ) (a b : Fin 10) :
    (gl5Mat A * gl5Mat B) a b = if a.1 % 2 = b.1 % 2 then (2 : ℂ)⁻¹ * ((A * B) (mode a) (mode b) + (B * A) (mode b) (mode a))
      else (if a.1 % 2 = 0 then (1 : ℂ) else -1) * (2 : ℂ)⁻¹ * Complex.I * ((A * B) (mode a) (mode b) - (B * A) (mode b) (mode a)) := by
  rw [Matrix.mul_apply, sum_fin10_pairs]
  have hc : (a.1 % 2 = 0 ∧ b.1 % 2 = 0) ∨ (a.1 % 2 = 0 ∧ b.1 % 2 = 1) ∨ (a.1 % 2 = 1 ∧ b.1 % 2 = 0) ∨ (a.1 % 2 = 1 ∧ b.1 % 2 = 1) := by omega
  rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simp only [ha, hb, ↓reduceIte, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [gl5Mat, ha, hb, mod_evenIdx, mod_oddIdx, mode_evenIdx, mode_oddIdx, Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte]; linear_combination -(A (mode a) k + A k (mode a)) * (B k (mode b) + B (mode b) k) / 4 * Complex.I_mul_I
  · simp only [ha, hb, Nat.zero_ne_one, ↓reduceIte, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [gl5Mat, ha, hb, mod_evenIdx, mod_oddIdx, mode_evenIdx, mode_oddIdx, Nat.zero_ne_one, ↓reduceIte]; ring
  · simp only [ha, hb, Nat.one_ne_zero, ↓reduceIte, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [gl5Mat, ha, hb, mod_evenIdx, mod_oddIdx, mode_evenIdx, mode_oddIdx, Nat.one_ne_zero, ↓reduceIte]; ring
  · simp only [ha, hb, ↓reduceIte, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [gl5Mat, ha, hb, mod_evenIdx, mod_oddIdx, mode_evenIdx, mode_oddIdx, Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte]; linear_combination -(A (mode a) k + A k (mode a)) * (B k (mode b) + B (mode b) k) / 4 * Complex.I_mul_I

def gl5ToSO10 : Matrix (Fin 5) (Fin 5) ℂ →ₗ⁅ℂ⁆ so10Lie where
  toFun A := ⟨gl5Mat A, gl5Mat_skew A⟩
  map_add' A B := Subtype.ext <| by ext a b; change gl5Mat (A + B) a b = gl5Mat A a b + gl5Mat B a b; simp only [gl5Mat, Matrix.add_apply]; split_ifs <;> ring
  map_smul' c A := Subtype.ext <| by ext a b; change gl5Mat (c • A) a b = c * gl5Mat A a b; simp only [gl5Mat, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring
  map_lie' {A B} := Subtype.ext <| by ext a b; change gl5Mat (A * B - B * A) a b = (gl5Mat A * gl5Mat B - gl5Mat B * gl5Mat A) a b; rw [Matrix.sub_apply, gl5Mat_mul_apply A B, gl5Mat_mul_apply B A]; simp only [gl5Mat, Matrix.sub_apply]; split_ifs <;> ring
def su5ToSO10 : SpecialLinear.sl (Fin 5) ℂ →ₗ⁅ℂ⁆ so10Lie := gl5ToSO10.comp (LieSubalgebra.incl _)
def u1XGen : so10Lie := gl5ToSO10 ((2 : ℂ) • 1)
theorem u1XGen_comm_su5ToSO10 (A : SpecialLinear.sl (Fin 5) ℂ) : ⁅u1XGen, su5ToSO10 A⁆ = 0 := by
  change ⁅gl5ToSO10 ((2 : ℂ) • 1), gl5ToSO10 A.1⁆ = 0; rw [← LieHom.map_lie]
  rw [show ⁅(2 : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ), A.1⁆ = 0 from by change ((2 : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ)) * A.1 - A.1 * ((2 : ℂ) • 1) = 0; simp, map_zero]

theorem rho32Mat_u1XGen : rho32Mat u1XGen = Matrix.diagonal (fun s : State => 2 * (occCount s : ℂ) - 5) := by
  have h00 : ∀ j k : Fin 5, u1XGen.1 (evenIdx j) (evenIdx k) = 0 := fun j k => by change gl5Mat ((2 : ℂ) • 1) _ _ = 0; simp [gl5Mat, mode_evenIdx, mod_evenIdx, Matrix.one_apply, eq_comm]
  have h11 : ∀ j k : Fin 5, u1XGen.1 (oddIdx j) (oddIdx k) = 0 := fun j k => by change gl5Mat ((2 : ℂ) • 1) _ _ = 0; simp [gl5Mat, mode_oddIdx, mod_oddIdx, Matrix.one_apply, eq_comm]
  have h01 : ∀ j k : Fin 5, u1XGen.1 (evenIdx j) (oddIdx k) = if j = k then 2 * Complex.I else 0 := fun j k => by
    change gl5Mat ((2 : ℂ) • 1) _ _ = _; simp only [gl5Mat, mode_evenIdx, mode_oddIdx, mod_evenIdx, mod_oddIdx, Nat.zero_ne_one, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : j = k
    · subst h; simp; ring
    · simp [h, Ne.symm h]
  have h10 : ∀ j k : Fin 5, u1XGen.1 (oddIdx j) (evenIdx k) = if j = k then -(2 * Complex.I) else 0 := fun j k => by rw [so10Lie_entry_swap u1XGen, h01 k j]; split_ifs <;> simp_all [eq_comm]
  have hpair : ∀ (j : Fin 5) (s t : State), (4 * Complex.I) * (gamma (evenIdx j) * gamma (oddIdx j)) s t = if s = t then 4 * (if s j then (1 : ℂ) else -1) else 0 := fun j s t => by
    rw [gamma_mul_apply, mode_evenIdx, mode_oddIdx, flip_flip]; by_cases hst : s = t
    · subst hst; simp only [↓reduceIte, gammaCoeff, mode_evenIdx, mode_oddIdx, mod_evenIdx, show (oddIdx j).1 % 2 ≠ 0 by simp [mod_oddIdx], jwSign_flip_of_ge (le_refl _), flip_apply_self]
      have hsq := jwSign_mul_self j s; cases s j <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      · linear_combination 4 * (jwSign j s * jwSign j s) * Complex.I_mul_I + (-4 : ℂ) * hsq
      · linear_combination -4 * (jwSign j s * jwSign j s) * Complex.I_mul_I + 4 * hsq
    · simp [hst, Ne.symm hst]
  ext s t; simp only [rho32Mat, Matrix.smul_apply, Matrix.sum_apply, Matrix.diagonal_apply, smul_eq_mul]; rw [sum_fin10_pairs]
  have hrow : ∀ j : Fin 5, (∑ b : Fin 10, u1XGen.1 (evenIdx j) b * (gamma (evenIdx j) * gamma b) s t) + (∑ b : Fin 10, u1XGen.1 (oddIdx j) b * (gamma (oddIdx j) * gamma b) s t) = if s = t then 4 * (if s j then (1 : ℂ) else -1) else 0 := fun j => by
    rw [sum_fin10_pairs, sum_fin10_pairs]; simp_rw [h00, h11, h01, h10, zero_mul, zero_add, add_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]; simp only [↓reduceIte]
    have hanti : gamma (oddIdx j) * gamma (evenIdx j) = -(gamma (evenIdx j) * gamma (oddIdx j)) := gamma_anticomm (by intro h; have := congrArg Fin.val h; dsimp [evenIdx, oddIdx] at this; omega)
    rw [hanti, Matrix.neg_apply, ← hpair j s t]; ring
  simp_rw [hrow]; by_cases hst : s = t
  · subst hst; simp only [↓reduceIte, ← Finset.mul_sum]
    have hoc : ∑ j : Fin 5, (if s j then (1 : ℂ) else -1) = 2 * (occCount s : ℂ) - 5 := by unfold occCount; push_cast; simp_rw [show ∀ j : Fin 5, (if s j then (1 : ℂ) else -1) = 2 * (if s j then (1 : ℂ) else 0) - 1 from fun j => by cases s j <;> norm_num, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
    rw [hoc]; ring
  · simp [hst]

theorem so10Spin16_su5_quadTrace (A B : SpecialLinear.sl (Fin 5) ℂ) : LinearMap.trace ℂ (EvenState → ℂ) (so10Spin16Rep (su5ToSO10 A) * so10Spin16Rep (su5ToSO10 B)) = 4 * Matrix.trace (A.1 * B.1) := by
  rw [so10Spin16_quadTrace]
  have htr : Matrix.trace ((su5ToSO10 A).1 * (su5ToSO10 B).1) = 2 * Matrix.trace (A.1 * B.1) := by
    change Matrix.trace (gl5Mat A.1 * gl5Mat B.1) = _; rw [Matrix.trace, sum_fin10_pairs]
    have hdiag : ∀ k : Fin 5, (gl5Mat A.1 * gl5Mat B.1) (evenIdx k) (evenIdx k) + (gl5Mat A.1 * gl5Mat B.1) (oddIdx k) (oddIdx k) = (A.1 * B.1) k k + (B.1 * A.1) k k := fun k => by rw [gl5Mat_mul_apply, gl5Mat_mul_apply]; simp only [mode_evenIdx, mode_oddIdx, ↓reduceIte]; ring
    simp_rw [Matrix.diag, hdiag, Finset.sum_add_distrib]; change Matrix.trace (A.1 * B.1) + Matrix.trace (B.1 * A.1) = _; rw [Matrix.trace_mul_comm B.1 A.1]; ring
  rw [htr]; ring

abbrev EvenSector (k : ℕ) := { s : EvenState // occCount s.1 = k }
theorem evenSector_cards : Fintype.card (EvenSector 0) = 1 ∧ Fintype.card (EvenSector 2) = 10 ∧ Fintype.card (EvenSector 4) = 5 ∧ (∀ s : EvenState, occCount s.1 = 0 ∨ occCount s.1 = 2 ∨ occCount s.1 = 4) := by
  have hpart : ∀ s : EvenState, occCount s.1 = 0 ∨ occCount s.1 = 2 ∨ occCount s.1 = 4 := fun ⟨s, hs⟩ => by
    set n := occCount s; have hle : n ≤ 5 := occCount_le_five s; have hmod : n % 2 ≠ 1 := by simpa [stateParity, n] using hs
    omega
  have hcard : ∀ k : ℕ, k % 2 = 0 → Fintype.card (EvenSector k) = Nat.choose 5 k := fun k hk => by
    let e : EvenSector k ≃ (Finset.powersetCard k (Finset.univ : Finset (Fin 5))) :=
      ⟨fun ⟨⟨s, _⟩, hocc⟩ => ⟨Finset.univ.filter (fun j => s j = true), Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [← hocc, occCount, Finset.card_eq_sum_ones, Finset.sum_filter]⟩⟩,
       fun ⟨A, hA⟩ => have hocc : occCount (fun j => decide (j ∈ A)) = k := by unfold occCount; simp only [decide_eq_true_eq, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]; simpa using (Finset.mem_powersetCard.mp hA).2
         ⟨⟨fun j => decide (j ∈ A), by simp [stateParity, hocc, hk]⟩, hocc⟩,
       fun ⟨⟨s, _⟩, _⟩ => Subtype.ext <| Subtype.ext <| funext fun j => by cases hs : s j <;> simp [hs], fun ⟨A, _⟩ => Subtype.ext <| by ext j; simp⟩
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact ⟨by rw [hcard 0 rfl]; decide, by rw [hcard 2 rfl]; decide, by rw [hcard 4 rfl]; decide, hpart⟩
def su5BranchSubmodule (k : ℕ) : Submodule ℂ (EvenState → ℂ) where
  carrier := { v | ∀ s : EvenState, occCount s.1 ≠ k → v s = 0 }
  add_mem' h1 h2 s hs := by simp [h1 s hs, h2 s hs]
  zero_mem' _ _ := rfl
  smul_mem' c _ hv s hs := by simp [hv s hs]
theorem su5BranchSubmodule_invariant_and_charge (k : ℕ) (A : SpecialLinear.sl (Fin 5) ℂ) {v : EvenState → ℂ} (hv : v ∈ su5BranchSubmodule k) :
    so10Spin16Rep (su5ToSO10 A) v ∈ su5BranchSubmodule k ∧ so10Spin16Rep u1XGen v = (2 * (k : ℂ) - 5) • v := by
  have hdiag : ∀ w : EvenState → ℂ, ∀ s : EvenState, so10Spin16Rep u1XGen w s = (2 * (occCount s.1 : ℂ) - 5) * w s := fun w s => by
    change (evenBlock (rho32Mat u1XGen) *ᵥ w) s = _; rw [rho32Mat_u1XGen]
    have hD : evenBlock (Matrix.diagonal fun t : State => 2 * (occCount t : ℂ) - 5) = Matrix.diagonal fun t : EvenState => 2 * (occCount t.1 : ℂ) - 5 := by ext a b; simp [evenBlock, parityBlock, Matrix.diagonal_apply, Subtype.ext_iff]
    rw [hD, Matrix.mulVec_diagonal]
  have heig : so10Spin16Rep u1XGen v = (2 * (k : ℂ) - 5) • v := by
    ext s; rw [hdiag, Pi.smul_apply, smul_eq_mul]; by_cases hk : occCount s.1 = k
    · rw [hk]
    · rw [hv s hk, mul_zero, mul_zero]
  have hcomm : so10Spin16Rep u1XGen (so10Spin16Rep (su5ToSO10 A) v) = so10Spin16Rep (su5ToSO10 A) (so10Spin16Rep u1XGen v) := by
    have h0 := congrArg (fun M => M v) (congrArg so10Spin16Rep (u1XGen_comm_su5ToSO10 A)); rw [LieHom.map_lie, map_zero] at h0; exact sub_eq_zero.mp h0
  refine ⟨fun s hs => ?_, heig⟩
  have h1 : (2 * (occCount s.1 : ℂ) - 5) * so10Spin16Rep (su5ToSO10 A) v s = (2 * (k : ℂ) - 5) * so10Spin16Rep (su5ToSO10 A) v s := by rw [← hdiag, hcomm, heig, map_smul, Pi.smul_apply, smul_eq_mul]
  have hne : (2 * (occCount s.1 : ℂ) - 5) - (2 * (k : ℂ) - 5) ≠ 0 := fun h0 => hs (Nat.cast_injective (R := ℂ) (show (occCount s.1 : ℂ) = (k : ℂ) by linear_combination h0 / 2))
  exact (mul_eq_zero.mp (by linear_combination h1 : ((2 * (occCount s.1 : ℂ) - 5) - (2 * (k : ℂ) - 5)) * so10Spin16Rep (su5ToSO10 A) v s = 0)).resolve_left hne
theorem su5BranchSubmodule_finranks : Module.finrank ℂ (su5BranchSubmodule 0) = 1 ∧ Module.finrank ℂ (su5BranchSubmodule 2) = 10 ∧ Module.finrank ℂ (su5BranchSubmodule 4) = 5 := by
  have hfr : ∀ k : ℕ, Module.finrank ℂ (su5BranchSubmodule k) = Fintype.card (EvenSector k) := fun k => by
    let e : su5BranchSubmodule k ≃ₗ[ℂ] (EvenSector k → ℂ) := ⟨⟨⟨fun v s => v.1 s.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun f => ⟨fun s => if h : occCount s.1 = k then f ⟨s, h⟩ else 0, fun s hs => by simp [hs]⟩,
      fun ⟨v, hv⟩ => Subtype.ext (funext fun s => by dsimp; split_ifs with h; · rfl
                                                     · exact (hv s h).symm), fun f => funext fun ⟨s, hs⟩ => by simp [hs]⟩
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  obtain ⟨h0, h2, h4, _⟩ := evenSector_cards; exact ⟨by rw [hfr, h0], by rw [hfr, h2], by rw [hfr, h4]⟩
theorem so10Spin16_vs_16Bar_u1X_fifth_trace : LinearMap.trace ℂ (EvenState → ℂ) ((so10Spin16Rep u1XGen) ^ 5) = -1920 ∧ LinearMap.trace ℂ (OddState → ℂ) ((so10Spin16BarRep u1XGen) ^ 5) = 1920 := by
  have hP1 : ∀ p : Bool, so10ChiralRep p u1XGen = Matrix.toLin' (Matrix.diagonal fun s : ParityState p => 2 * (occCount s.1 : ℂ) - 5) := fun p => by
    change Matrix.toLin' (parityBlock p (rho32Mat u1XGen)) = _; rw [rho32Mat_u1XGen]; congr 1; ext s t; simp [parityBlock, Matrix.diagonal_apply, Subtype.ext_iff]
  have hE : LinearMap.trace ℂ (EvenState → ℂ) ((so10Spin16Rep u1XGen) ^ 5) = -1920 := by
    rw [hP1 false, ← toLin'_pow_end, Matrix.diagonal_pow, Matrix.trace_toLin'_eq, Matrix.trace_diagonal]; obtain ⟨h0, h2, h4, hpart⟩ := evenSector_cards
    have hterm : ∀ s : EvenState, ((2 * (occCount s.1 : ℂ) - 5) ^ 5) = (if occCount s.1 = 0 then (-5 : ℂ) ^ 5 else 0) + (if occCount s.1 = 2 then (-1 : ℂ) ^ 5 else 0) + (if occCount s.1 = 4 then (3 : ℂ) ^ 5 else 0) := fun s => by rcases hpart s with h | h | h <;> rw [h] <;> norm_num
    have hmul : ∀ (k : ℕ) (c : ℂ), (∑ s : EvenState, if occCount s.1 = k then c else 0) = (Fintype.card (EvenSector k) : ℂ) * c := fun k c => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
    simp only [Pi.pow_apply, hterm, Finset.sum_add_distrib]; rw [hmul 0, hmul 2, hmul 4, h0, h2, h4]; norm_num
  have hO : LinearMap.trace ℂ (OddState → ℂ) ((so10Spin16BarRep u1XGen) ^ 5) = 1920 := by
    rw [hP1 true, ← toLin'_pow_end, Matrix.diagonal_pow, Matrix.trace_toLin'_eq, Matrix.trace_diagonal]
    have hflip : ∀ s : State, occCount (fun j => !s j) = 5 - occCount s := fun s => by
      have hsum : occCount (fun j => !s j) + occCount s = 5 := by unfold occCount; rw [← Finset.sum_add_distrib]; exact (show ∑ j : Fin 5, ((if !s j then 1 else 0) + (if s j then 1 else 0)) = ∑ _j : Fin 5, 1 from Finset.sum_congr rfl fun j _ => by cases s j <;> simp).trans (by simp)
      omega
    let negEquiv : EvenState ≃ OddState :=
      ⟨fun ⟨s, hs⟩ => ⟨fun j => !s j, by set n := occCount s; have hle : n ≤ 5 := occCount_le_five s; have hmod : n % 2 ≠ 1 := by simpa [stateParity, n] using hs
                                         simp [stateParity, hflip s]; omega⟩,
       fun ⟨s, hs⟩ => ⟨fun j => !s j, by set n := occCount s; have hle : n ≤ 5 := occCount_le_five s; have hmod : n % 2 = 1 := by simpa [stateParity, n] using hs
                                         simp [stateParity, hflip s]; omega⟩,
       fun ⟨s, _⟩ => Subtype.ext <| funext fun j => Bool.not_not (s j), fun ⟨s, _⟩ => Subtype.ext <| funext fun j => Bool.not_not (s j)⟩
    rw [← Equiv.sum_comp negEquiv]
    have hterm : ∀ s : EvenState, (2 * (occCount (negEquiv s).1 : ℂ) - 5) ^ 5 = -((2 * (occCount s.1 : ℂ) - 5) ^ 5) := fun s => by change (2 * ((occCount (fun j => !s.1 j) : ℕ) : ℂ) - 5) ^ 5 = _; rw [hflip s.1, Nat.cast_sub (occCount_le_five s.1)]; push_cast; ring
    simp only [Pi.pow_apply, hterm, Finset.sum_neg_distrib]
    have hE' : ∑ s : EvenState, (2 * (occCount s.1 : ℂ) - 5) ^ 5 = -1920 := by simpa [hP1 false, ← toLin'_pow_end, Matrix.diagonal_pow, Matrix.trace_toLin'_eq, Matrix.trace_diagonal] using hE
    rw [hE']; norm_num
  exact ⟨hE, hO⟩
theorem so10Spin16_chiral_not_self_dual :
    (¬ ∃ e : (EvenState → ℂ) ≃ₗ[ℂ] (OddState → ℂ), ∀ X : so10Lie, e.conj (so10Spin16Rep X) = so10Spin16BarRep X) ∧
    (¬ ∃ e : (EvenState → ℂ) ≃ₗ[ℂ] (EvenState → ℂ), ∀ X : so10Lie, e.conj (so10Spin16Rep X) = Matrix.toLin' (-(so10Spin16Hom X)ᵀ)) := by
  obtain ⟨hE, hO⟩ := so10Spin16_vs_16Bar_u1X_fifth_trace; refine ⟨fun ⟨e, he⟩ => ?_, fun ⟨e, he⟩ => ?_⟩
  · have htr : LinearMap.trace ℂ (EvenState → ℂ) ((so10Spin16Rep u1XGen) ^ 5) = LinearMap.trace ℂ (OddState → ℂ) ((so10Spin16BarRep u1XGen) ^ 5) := by rw [← LinearMap.trace_conj' _ e, conj_pow, he u1XGen]
    rw [hE, hO] at htr; norm_num at htr
  · have htr : LinearMap.trace ℂ (EvenState → ℂ) ((so10Spin16Rep u1XGen) ^ 5) = -LinearMap.trace ℂ (EvenState → ℂ) ((so10Spin16Rep u1XGen) ^ 5) := by
      have h5 : (-(so10Spin16Hom u1XGen)ᵀ) ^ 5 = -((so10Spin16Hom u1XGen) ^ 5)ᵀ := by rw [neg_pow, show (-1 : Matrix EvenState EvenState ℂ) ^ 5 = -1 by norm_num, neg_one_mul, Matrix.transpose_pow]
      calc LinearMap.trace ℂ (EvenState → ℂ) ((so10Spin16Rep u1XGen) ^ 5) = LinearMap.trace ℂ (EvenState → ℂ) (Matrix.toLin' (-(so10Spin16Hom u1XGen)ᵀ) ^ 5) := by rw [← LinearMap.trace_conj' _ e, conj_pow, he u1XGen]
        _ = -LinearMap.trace ℂ (EvenState → ℂ) ((so10Spin16Rep u1XGen) ^ 5) := by rw [← toLin'_pow_end, h5, Matrix.trace_toLin'_eq, Matrix.trace_neg, Matrix.trace_transpose, ← Matrix.trace_toLin'_eq, toLin'_pow_end]; rfl
    rw [hE] at htr; norm_num at htr
end
end EverythingIsALie.Lie.SO10SpinorRepBridge
