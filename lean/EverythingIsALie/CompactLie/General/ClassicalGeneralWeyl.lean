/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.General.GroupCharacters
import EverythingIsALie.CompactLie.Classical.SpAndSOCharacters
import EverythingIsALie.CompactLie.General.TorusWeylBase

/-!
# All-Rank Compact Classical Weyl Integration for `Sp(k)`, `SO(2k + 1)`, and `SO(2k)`

All-rank signed permutation Weyl groups `W(C_k) = W(B_k)` of order `2^k k!` and `W(D_k)` of order
`2^{k-1} k!`, `CompactWeylData k` instances `spCompactWeylData`, `soOddCompactWeylData`, and
`soEvenCompactWeylData`, Weyl alternating sums and determinant identities, exact all-rank
`k`-dimensional Weyl-measure orthogonality derived from `compact_weylAlt_orthogonality`, `Sp(k)`
center parity, the all-rank `Sp(k)` fundamental `2k`-Pieri rule, and concrete representation
bridges (`1`, `2k`, `adj` for `Sp(k)`; vector representations for `SO(2k + 1)` and `SO(2k)`).
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix BigOperators
noncomputable section

private abbrev eI (n : ℤ) (θ : ℝ) : ℂ := Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)
private lemma eI_mul (a b : ℤ) (t : ℝ) : eI a t * eI b t = eI (a + b) t := by unfold eI; rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma eI_add (n : ℤ) (s t : ℝ) : eI n (s + t) = eI n s * eI n t := by unfold eI; rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma star_eI (n : ℤ) (t : ℝ) : star (eI n t) = eI (-n) t := by unfold eI; rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
private lemma eI_pi (n : ℤ) : eI n Real.pi = (-1 : ℂ) ^ n := by unfold eI; rw [show (n : ℂ) * (Real.pi : ℂ) * Complex.I = (n : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring, Complex.exp_int_mul, Complex.exp_pi_mul_I]
private lemma eI_add_inv_eq_cos (θ : ℝ) : eI 1 θ + eI (-1) θ = 2 * (Real.cos θ : ℂ) := by rw [Complex.ofReal_cos, Complex.cos]; unfold eI; simp; ring
private lemma eI_half_even {n : ℤ} (h : 2 ∣ n) (t : ℝ) : eI n (t / 2) = eI (n / 2) t := by obtain ⟨m, rfl⟩ := h; unfold eI; congr 1; rw [Int.mul_ediv_cancel_left m (by norm_num)]; push_cast; ring
private lemma prod_ite_neg_one {k : ℕ} {R : Type*} [CommRing R] (ε : Fin k → Bool) : (∏ i : Fin k, if ε i then (-1 : R) else 1) = (-1 : R) ^ (Finset.univ.filter (fun i : Fin k => ε i = true)).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => ε i = true), (Finset.prod_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2] : (∏ x ∈ _, _) = ∏ _ ∈ _, (-1 : R)), Finset.prod_const, Finset.prod_eq_one fun x hx => by simp [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hx).2], mul_one]

/-! ### 1. `k`-Dimensional Iterated Torus Integral Aliases (`torusInt`) -/

/-- Alias for the shared `k`-dimensional torus integral `torusIntegral` over `[0, 2π]^k`. -/
abbrev torusInt := torusIntegral
theorem torusInt_const_mul (c : ℂ) : ∀ {k : ℕ} (f : (Fin k → ℝ) → ℂ), torusInt k (fun θ => c * f θ) = c * torusInt k f := fun {_} f => torusIntegral_const_mul _ c f
theorem torusInt_continuous {α : Type*} [TopologicalSpace α] : ∀ {k : ℕ} {f : α × (Fin k → ℝ) → ℂ}, Continuous f → Continuous (fun x => torusInt k (fun v => f (x, v))) := fun {k} {f} hf => continuous_torusIntegral k (F := fun x v => f (x, v)) hf
theorem torusInt_finsetSum {ι : Type*} (s : Finset ι) : ∀ {k : ℕ} (f : ι → (Fin k → ℝ) → ℂ), (∀ i ∈ s, Continuous (f i)) → torusInt k (fun θ => ∑ i ∈ s, f i θ) = ∑ i ∈ s, torusInt k (f i) := fun {k} _ hf => torusIntegral_finsetSum k s hf
theorem torusInt_fourier : ∀ (k : ℕ) (m : Fin k → ℤ), torusInt k (fun θ => ∏ i : Fin k, Complex.exp ((m i : ℂ) * (θ i : ℂ) * Complex.I)) = if m = 0 then (2 * Real.pi : ℂ) ^ k else 0 := torusIntegral_fourier
private lemma torusInt_comp_div_two : ∀ (k : ℕ) {f : (Fin k → ℝ) → ℂ},
    Continuous f → (∀ (θ : Fin k → ℝ) (i : Fin k), f (Function.update θ i (θ i + Real.pi)) = f θ) → torusIntegral k (fun θ => f (fun i => θ i / 2)) = torusIntegral k f
  | 0, _, _, _ => by simp only [torusIntegral]; congr 1; exact Subsingleton.elim _ _
  | k + 1, f, hf, hper => by
    have hfc : Continuous (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) := continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
    have hinner (t : ℝ) : torusIntegral k (fun v => f (fun i => (Fin.cons t v : Fin (k + 1) → ℝ) i / 2)) = torusIntegral k (fun v => f (Fin.cons (t / 2) v)) := by
      simp_rw [show ∀ v : Fin k → ℝ, (fun i : Fin (k + 1) => (Fin.cons t v : Fin (k + 1) → ℝ) i / 2) = Fin.cons (t / 2) (fun j => v j / 2) from fun _ => funext fun i => Fin.cases rfl (fun _ => rfl) i]
      exact torusInt_comp_div_two k (f := fun v => f (Fin.cons (t / 2) v)) (hf.comp (hfc.comp (continuous_const.prodMk continuous_id))) fun v j => by
        rw [show (Fin.cons (t / 2) (Function.update v j (v j + Real.pi)) : Fin (k + 1) → ℝ) = Function.update (Fin.cons (t / 2) v) j.succ ((Fin.cons (t / 2) v : Fin (k + 1) → ℝ) j.succ + Real.pi) from funext fun i => Fin.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]) (fun l => by by_cases h : l = j <;> simp [h]) i, hper]
    let H : ℝ → ℂ := fun u => torusIntegral k (fun v => f (Fin.cons u v)); have hHc : Continuous H := continuous_torusIntegral k (hf.comp hfc)
    have hHp (u : ℝ) : H (u + Real.pi) = H u := by simp only [H]; congr 1; funext v; rw [show (Fin.cons (u + Real.pi) v : Fin (k + 1) → ℝ) = Function.update (Fin.cons u v) 0 ((Fin.cons u v : Fin (k + 1) → ℝ) 0 + Real.pi) from funext fun i => Fin.cases (by simp) (fun _ => by simp) i, hper]
    have hsub : ∫ t in (0 : ℝ)..(2 * Real.pi), H (t / 2) = (2 : ℂ) * ∫ u in (0 : ℝ)..Real.pi, H u := by have h := intervalIntegral.integral_comp_div (f := H) (a := (0 : ℝ)) (b := 2 * Real.pi) (by norm_num : (2 : ℝ) ≠ 0); rw [zero_div, show (2 * Real.pi : ℝ) / 2 = Real.pi by ring, Complex.real_smul] at h; exact_mod_cast h
    have hshift : ∫ u in Real.pi..(2 * Real.pi), H u = ∫ u in (0 : ℝ)..Real.pi, H u := by have h := (intervalIntegral.integral_comp_add_right H Real.pi (a := (0 : ℝ)) (b := Real.pi)).symm; rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at h; simpa [hHp] using h
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hHc.intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi) (hHc.intervalIntegrable (μ := MeasureTheory.volume) Real.pi (2 * Real.pi))
    simp only [torusIntegral, hinner]; change ∫ t in (0 : ℝ)..(2 * Real.pi), H (t / 2) = ∫ t in (0 : ℝ)..(2 * Real.pi), H t; rw [hsub, ← hsplit, hshift]; ring

/-! ### 2. All-Rank Signed Permutation Weyl Groups `W(C_k) = W(B_k)` and `W(D_k)` -/

/-- Hyperoctahedral Weyl group `W(C_k) = W(B_k) = (ℤ₂)^k ⋊ S_k` and even-sign subgroup `W(D_k)`. -/
abbrev SignedPerm (k : ℕ) := Equiv.Perm (Fin k) × (Fin k → Bool)
def signedPermSign {k : ℕ} (w : SignedPerm k) : ℤ := (Equiv.Perm.sign w.1 : ℤ) * ∏ i : Fin k, (if w.2 i then (-1 : ℤ) else 1)
abbrev EvenSignedPerm (k : ℕ) := { w : SignedPerm k // Even (Finset.univ.filter (fun i : Fin k => w.2 i = true)).card }
theorem signedPermSign_sq {k : ℕ} (w : SignedPerm k) : signedPermSign w * signedPermSign w = 1 := by
  unfold signedPermSign; have h1 : (Equiv.Perm.sign w.1 : ℤ) * (Equiv.Perm.sign w.1 : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have h2 : (∏ i : Fin k, if w.2 i then (-1 : ℤ) else 1) * (∏ i : Fin k, if w.2 i then (-1 : ℤ) else 1) = 1 := by rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ => by cases w.2 i <;> norm_num
  linear_combination (∏ i : Fin k, if w.2 i then (-1 : ℤ) else 1) ^ 2 * h1 + h2
theorem card_signedPerm (k : ℕ) : Fintype.card (SignedPerm k) = 2 ^ k * k.factorial := by simp [SignedPerm, Fintype.card_perm, Fintype.card_fin, mul_comm]
private lemma card_filter_cons_bool {m : ℕ} (b : Bool) (ε : Fin m → Bool) :
    (Finset.univ.filter (fun i : Fin (m + 1) => (Fin.cons b ε : Fin (m + 1) → Bool) i = true)).card = (if b = true then 1 else 0) + (Finset.univ.filter (fun j : Fin m => ε j = true)).card := by
  have hs : ∀ {n : ℕ} (f : Fin n → Bool), (Finset.univ.filter (fun i : Fin n => f i = true)).card = ∑ i : Fin n, if f i = true then 1 else 0 := fun _ => by simp [Finset.sum_boole]
  rw [hs, hs, Fin.sum_univ_succ]; rfl
theorem card_evenSignedPerm (k : ℕ) (hk : 1 ≤ k) : Fintype.card (EvenSignedPerm k) = 2 ^ (k - 1) * k.factorial := by
  cases k with | zero => omega | succ m =>
    let e : EvenSignedPerm (m + 1) ≃ Equiv.Perm (Fin (m + 1)) × (Fin m → Bool) :=
      { toFun := fun w => (w.1.1, Fin.tail w.1.2)
        invFun := fun p => ⟨(p.1, (Fin.cons (decide (Odd (Finset.univ.filter (fun j : Fin m => p.2 j = true)).card)) p.2 : Fin (m + 1) → Bool)), by
          change Even (Finset.univ.filter (fun i : Fin (m + 1) => (Fin.cons (decide (Odd (Finset.univ.filter (fun j : Fin m => p.2 j = true)).card)) p.2 : Fin (m + 1) → Bool) i = true)).card
          rw [card_filter_cons_bool]; by_cases ho : Odd (Finset.univ.filter (fun j : Fin m => p.2 j = true)).card; { rw [decide_eq_true ho, if_pos rfl]; exact Odd.add_odd odd_one ho }; { rw [decide_eq_false ho]; simpa using Nat.not_odd_iff_even.mp ho }⟩
        left_inv := fun ⟨⟨σ, ε⟩, hε⟩ => Subtype.ext <| Prod.ext rfl <| funext fun i => Fin.cases (by
          dsimp only; rw [Fin.cons_zero]; have hc := card_filter_cons_bool (ε 0) (Fin.tail ε); rw [Fin.cons_self_tail] at hc; rw [hc] at hε
          cases h0 : ε 0; { rw [h0] at hε; simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hε; exact decide_eq_false (Nat.not_odd_iff_even.mpr hε) }
          · rw [h0] at hε; simp only [↓reduceIte] at hε; exact decide_eq_true (show Odd _ from by rcases hε with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩)) (fun _ => rfl) i
        right_inv := fun ⟨_, ε'⟩ => Prod.ext rfl (by dsimp only; exact Fin.tail_cons (α := fun _ => Bool) _ ε') }
    rw [Fintype.card_congr e]; simp [Fintype.card_perm, Fintype.card_fin, mul_comm]

/-- Signed permutation action on integer weights and dominant `D_k` predicate `v_0 > ⋯ > v_{k-2} > |v_{k-1}|`. -/
def signedFreq (k : ℕ) (w : SignedPerm k) (v : Fin k → ℤ) (i : Fin k) : ℤ := if w.2 i then -v (w.1 i) else v (w.1 i)
def IsDominantD (k : ℕ) (v : Fin k → ℤ) : Prop := ∀ i j : Fin k, i < j → |v j| < v i
private lemma strictAnti_perm_eq_one {k : ℕ} {v₁ v₂ : Fin k → ℤ} (hv₁ : StrictAnti v₁) (hv₂ : StrictAnti v₂) (π : Equiv.Perm (Fin k)) (h : ∀ j, v₁ j = v₂ (π j)) : π = 1 ∧ v₁ = v₂ := by
  have hπ : π = 1 := Equiv.Perm.ext fun j => Fin.ext <| by
    have hc (v : Fin k → ℤ) (hv : StrictAnti v) (r : Fin k) : (Finset.univ.filter (fun x : Fin k => v r < v x)).card = r.1 := by
      rw [show Finset.univ.filter (fun x : Fin k => v r < v x) = Finset.univ.filter (· < r) from Finset.ext fun x => by simp [hv.lt_iff_gt]]
      exact (Finset.card_bij (fun x _ => x.1) (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2) (fun _ _ _ _ h => Fin.ext h) (fun n hn => ⟨⟨n, lt_trans (Finset.mem_range.mp hn) r.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)).trans (Finset.card_range r.1)
    have heq : (Finset.univ.filter (fun x : Fin k => v₁ j < v₁ x)).card = (Finset.univ.filter (fun y : Fin k => v₂ (π j) < v₂ y)).card :=
      Finset.card_bij (fun x _ => π x) (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← h j, ← h x]; exact (Finset.mem_filter.mp hx).2⟩) (fun _ _ _ _ hxy => π.injective hxy)
        (fun y hy => ⟨π.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h j, h (π.symm y), π.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2⟩, π.apply_symm_apply y⟩)
    rw [hc v₁ hv₁ j, hc v₂ hv₂ (π j)] at heq; exact heq.symm
  exact ⟨hπ, funext fun j => by simpa [hπ] using h j⟩
theorem signedFreq_injective {k : ℕ} {v₁ v₂ : Fin k → ℤ} {w₁ w₂ : SignedPerm k} (hv₁ : StrictAnti v₁) (hp₁ : ∀ i, 0 < v₁ i) (hv₂ : StrictAnti v₂) (hp₂ : ∀ i, 0 < v₂ i)
    (heq : signedFreq k w₁ v₁ = signedFreq k w₂ v₂) : v₁ = v₂ ∧ w₁ = w₂ := by
  have hε : w₁.2 = w₂.2 := funext fun i => by have hi := congrFun heq i; have h1 := hp₁ (w₁.1 i); have h2 := hp₂ (w₂.1 i); cases h1b : w₁.2 i <;> cases h2b : w₂.2 i <;> simp [signedFreq, h1b, h2b] at hi <;> first | rfl | omega
  have habs (i : Fin k) : v₁ (w₁.1 i) = v₂ (w₂.1 i) := by have hi := congrFun heq i; have hbi := congrFun hε i; cases hb : w₁.2 i <;> rw [hb] at hbi <;> simp [signedFreq, hb, ← hbi] at hi <;> omega
  obtain ⟨hπ, hv⟩ := strictAnti_perm_eq_one hv₁ hv₂ (w₁.1.symm.trans w₂.1) fun j => by simpa using habs (w₁.1.symm j)
  exact ⟨hv, Prod.ext (Equiv.Perm.ext fun j => by have := Equiv.Perm.ext_iff.mp hπ (w₁.1 j); simpa using this.symm) hε⟩
theorem evenSignedFreq_injective {k : ℕ} {v₁ v₂ : Fin k → ℤ} {w₁ w₂ : EvenSignedPerm k} (hv₁ : IsDominantD k v₁) (hv₂ : IsDominantD k v₂)
    (heq : signedFreq k w₁.1 v₁ = signedFreq k w₂.1 v₂) : v₁ = v₂ ∧ w₁ = w₂ := by
  have hsa {v : Fin k → ℤ} (hv : IsDominantD k v) : StrictAnti (fun i => |v i|) := fun i j hij => lt_of_lt_of_le (hv i j hij) (le_abs_self _)
  have habs (i : Fin k) : |v₁ (w₁.1.1 i)| = |v₂ (w₂.1.1 i)| := by have hi := congrArg abs (congrFun heq i); cases h1 : w₁.1.2 i <;> cases h2 : w₂.1.2 i <;> simpa [signedFreq, h1, h2] using hi
  obtain ⟨hπ, _⟩ := strictAnti_perm_eq_one (hsa hv₁) (hsa hv₂) (w₁.1.1.symm.trans w₂.1.1) fun j => by simpa using habs (w₁.1.1.symm j)
  have hσ : w₁.1.1 = w₂.1.1 := Equiv.Perm.ext fun j => by have := Equiv.Perm.ext_iff.mp hπ (w₁.1.1 j); simpa using this.symm
  cases k with | zero => exact ⟨Subsingleton.elim _ _, Subtype.ext (Prod.ext hσ (Subsingleton.elim _ _))⟩ | succ m =>
    let i₀ : Fin (m + 1) := w₁.1.1.symm (Fin.last m)
    have hne (i : Fin (m + 1)) (hi : i ≠ i₀) : w₁.1.2 i = w₂.1.2 i := by
      have hlt : w₁.1.1 i < Fin.last m := lt_of_le_of_ne (Fin.le_last _) fun h => hi (by simp [i₀, ← h])
      have hp1 := lt_of_le_of_lt (abs_nonneg _) (hv₁ _ _ hlt); have hp2 := lt_of_le_of_lt (abs_nonneg _) (hv₂ _ _ hlt)
      have hveq := congrFun heq i; cases h1 : w₁.1.2 i <;> cases h2 : w₂.1.2 i <;> simp [signedFreq, h1, h2, ← hσ] at hveq <;> first | rfl | omega
    have hε : w₁.1.2 = w₂.1.2 := funext fun i => by
      by_cases hi : i = i₀; swap; exact hne i hi
      subst hi; have hc (ε : Fin (m + 1) → Bool) : (Finset.univ.filter (fun j : Fin (m + 1) => ε j = true)).card = (if ε i₀ = true then 1 else 0) + (Finset.univ.erase i₀ |>.filter (fun j => ε j = true)).card := by
        have hs : ∀ s : Finset (Fin (m + 1)), (s.filter (fun j => ε j = true)).card = ∑ j ∈ s, if ε j = true then 1 else 0 := fun _ => by simp [Finset.sum_boole]
        rw [hs, hs, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hr : (Finset.univ.erase i₀ |>.filter (fun j => w₁.1.2 j = true)) = (Finset.univ.erase i₀ |>.filter (fun j => w₂.1.2 j = true)) :=
        Finset.ext fun j => by simp only [Finset.mem_filter, Finset.mem_erase]; exact ⟨fun ⟨⟨h, u⟩, b⟩ => ⟨⟨h, u⟩, hne j h ▸ b⟩, fun ⟨⟨h, u⟩, b⟩ => ⟨⟨h, u⟩, (hne j h).symm ▸ b⟩⟩
      have hw1 := w₁.2; have hw2 := w₂.2; rw [hc] at hw1 hw2; rw [hr] at hw1
      cases h1 : w₁.1.2 i₀ <;> cases h2 : w₂.1.2 i₀ <;> first | rfl | (rw [h1] at hw1; rw [h2] at hw2; rcases hw1 with ⟨a, ha⟩; rcases hw2 with ⟨b, hb⟩; simp at ha hb; omega)
    exact ⟨funext fun j => by have h := congrFun heq (w₁.1.1.symm j); simp only [signedFreq, ← hσ, ← hε, Equiv.apply_symm_apply] at h; cases hb : w₁.1.2 (w₁.1.1.symm j) <;> simp [hb] at h <;> omega, Subtype.ext (Prod.ext hσ hε)⟩

/-- Semidirect product group `W(B_k) = W(C_k) = (ℤ₂)^k ⋊ S_k` and even-flip subgroup `W(D_k)`. -/
@[ext] structure WeylBC (k : ℕ) where
  perm : Equiv.Perm (Fin k)
  flip : Fin k → Bool
deriving DecidableEq
private def weylBCEquiv (k : ℕ) : WeylBC k ≃ SignedPerm k where toFun w := (w.perm.symm, w.flip); invFun p := ⟨p.1.symm, p.2⟩; left_inv _ := WeylBC.ext (by simp) rfl; right_inv _ := Prod.ext (by simp) rfl
instance (k : ℕ) : Fintype (WeylBC k) := Fintype.ofEquiv (SignedPerm k) (weylBCEquiv k).symm
theorem card_weylBC (k : ℕ) : Fintype.card (WeylBC k) = 2 ^ k * k.factorial := (Fintype.card_congr (weylBCEquiv k)).trans (card_signedPerm k)
instance (k : ℕ) : Group (WeylBC k) where
  one := ⟨1, fun _ => false⟩; mul a b := ⟨a.perm * b.perm, fun i => xor (a.flip i) (b.flip (a.perm.symm i))⟩; inv a := ⟨a.perm⁻¹, fun i => a.flip (a.perm i)⟩
  mul_assoc a b c := WeylBC.ext (mul_assoc _ _ _) (funext fun i => by change xor (xor (a.flip i) (b.flip (a.perm.symm i))) (c.flip ((a.perm * b.perm).symm i)) = xor (a.flip i) (xor (b.flip (a.perm.symm i)) (c.flip (b.perm.symm (a.perm.symm i)))); simp [Equiv.Perm.mul_def])
  one_mul a := WeylBC.ext (one_mul _) (funext fun i => by change xor false (a.flip ((1 : Equiv.Perm (Fin k)).symm i)) = a.flip i; simp [Equiv.Perm.one_def])
  mul_one a := WeylBC.ext (mul_one _) (funext fun i => by change xor (a.flip i) false = a.flip i; simp)
  inv_mul_cancel a := WeylBC.ext (inv_mul_cancel _) (funext fun i => by change xor (a.flip (a.perm i)) (a.flip (a.perm⁻¹.symm i)) = false; simp [Equiv.Perm.inv_def])
private def weylBCFlipSign (k : ℕ) : WeylBC k →* ℤˣ where
  toFun w := ∏ i : Fin k, if w.flip i then (-1 : ℤˣ) else 1; map_one' := by simp [show (1 : WeylBC k).flip = fun _ => false from rfl]
  map_mul' a b := by
    have hm (i : Fin k) : (if xor (a.flip i) (b.flip (a.perm.symm i)) then (-1 : ℤˣ) else 1) = (if a.flip i then (-1 : ℤˣ) else 1) * (if b.flip (a.perm.symm i) then (-1 : ℤˣ) else 1) := by cases a.flip i <;> cases b.flip (a.perm.symm i) <;> decide
    change (∏ i, if xor (a.flip i) (b.flip (a.perm.symm i)) then (-1 : ℤˣ) else 1) = _; simp_rw [hm, Finset.prod_mul_distrib]; rw [Equiv.prod_comp a.perm.symm (fun i => if b.flip i then (-1 : ℤˣ) else 1)]
private def weylBCSign (k : ℕ) : WeylBC k →* ℤˣ where
  toFun w := Equiv.Perm.sign w.perm * weylBCFlipSign k w; map_one' := by simp [show (1 : WeylBC k).perm = 1 from rfl]
  map_mul' a b := by change Equiv.Perm.sign (a.perm * b.perm) * weylBCFlipSign k (a * b) = _; rw [map_mul, map_mul]; exact mul_mul_mul_comm _ _ _ _
private lemma weylBCSign_eq (k : ℕ) (w : WeylBC k) : (weylBCSign k w : ℤ) = signedPermSign (weylBCEquiv k w) := by
  have hs : Equiv.Perm.sign w.perm.symm = Equiv.Perm.sign w.perm := by change Equiv.Perm.sign w.perm⁻¹ = _; rw [map_inv]; rcases Int.units_eq_one_or (Equiv.Perm.sign w.perm) with h | h <;> simp [h]
  simp only [weylBCSign, weylBCFlipSign, signedPermSign, weylBCEquiv, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, Units.val_mul, hs]; congr 1
  rw [show ((∏ i : Fin k, if w.flip i then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) = Units.coeHom ℤ (∏ i : Fin k, if w.flip i then (-1 : ℤˣ) else 1) from rfl, map_prod]
  exact Finset.prod_congr rfl fun i _ => by by_cases hf : w.flip i = true <;> simp [hf]
private lemma weylBCFlipSign_eq_one_iff (k : ℕ) (w : WeylBC k) : weylBCFlipSign k w = 1 ↔ Even (Finset.univ.filter (fun i : Fin k => w.flip i = true)).card := by
  have hval : (weylBCFlipSign k w : ℤ) = (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin k => w.flip i = true)).card := by
    rw [show (weylBCFlipSign k w : ℤ) = Units.coeHom ℤ (∏ i : Fin k, if w.flip i then (-1 : ℤˣ) else 1) from rfl, map_prod,
      (Finset.prod_congr rfl fun i _ => by by_cases hf : w.flip i = true <;> simp [hf] : (∏ i, _) = ∏ i, if w.flip i then (-1 : ℤ) else 1), prod_ite_neg_one]
  rw [← Units.val_eq_one, hval, neg_one_pow_eq_one_iff_even (by norm_num)]
instance weylBCMulAction (k : ℕ) : MulAction (WeylBC k) (Fin k → ℤ) where
  smul w v := signedFreq k (weylBCEquiv k w) v
  one_smul v := funext fun i => by change signedFreq k (weylBCEquiv k 1) v i = v i; simp [signedFreq, weylBCEquiv, show (1 : WeylBC k).perm = 1 from rfl, show (1 : WeylBC k).flip = fun _ => false from rfl, Equiv.Perm.one_def]
  mul_smul a b v := funext fun i => by
    change signedFreq k (weylBCEquiv k (a * b)) v i = signedFreq k (weylBCEquiv k a) (signedFreq k (weylBCEquiv k b) v) i
    simp only [signedFreq, weylBCEquiv, Equiv.coe_fn_mk, show (a * b).perm = a.perm * b.perm from rfl, show (a * b).flip = fun j => xor (a.flip j) (b.flip (a.perm.symm j)) from rfl, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
    by_cases h1 : a.flip i = true <;> by_cases h2 : b.flip (a.perm.symm i) = true <;> simp [h1, h2]
private lemma weylBC_smul_add (k : ℕ) (w : WeylBC k) (x y : Fin k → ℤ) : w • (x + y) = w • x + w • y := funext fun i => by
  change signedFreq k (weylBCEquiv k w) (x + y) i = signedFreq k (weylBCEquiv k w) x i + signedFreq k (weylBCEquiv k w) y i
  simp only [signedFreq, weylBCEquiv, Equiv.coe_fn_mk, Pi.add_apply]; by_cases hf : w.flip i = true <;> simp [hf]; ring
private lemma strictAnti_of_adj {k : ℕ} {v : Fin k → ℤ} (h : ∀ a b : Fin k, a.1 + 1 = b.1 → v b < v a) : StrictAnti v := by
  have hs : ∀ d : ℕ, ∀ a b : Fin k, a.1 + d + 1 = b.1 → v b < v a := fun d => by induction d with | zero => intro a b hab; exact h a b (by omega) | succ d ih => intro a b hab; exact lt_trans (h ⟨a.1 + d + 1, by omega⟩ b (by dsimp; omega)) (ih a ⟨a.1 + d + 1, by omega⟩ rfl)
  intro a b hab; exact hs (b.1 - a.1 - 1) a b (by omega)
private def spSimpleCoroots (k : ℕ) (i j : Fin k) : ℤ := if j.1 = i.1 then 1 else if j.1 = i.1 + 1 then -1 else 0
private def soOddSimpleCoroots (k : ℕ) (i j : Fin k) : ℤ := if i.1 + 1 < k then spSimpleCoroots k i j else if j.1 = i.1 then 2 else 0
private lemma spSimpleCoroots_dot (k : ℕ) (i : Fin k) (v : Fin k → ℤ) : spSimpleCoroots k i ⬝ᵥ v = if h : i.1 + 1 < k then v i - v ⟨i.1 + 1, h⟩ else v i := by
  have ht (j : Fin k) : spSimpleCoroots k i j * v j = (if j = i then v j else 0) + (if h : i.1 + 1 < k then if j = ⟨i.1 + 1, h⟩ then -v j else 0 else 0) := by unfold spSimpleCoroots; split_ifs <;> (simp_all [Fin.ext_iff]; try omega)
  simp only [dotProduct, ht, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; split_ifs <;> simp [sub_eq_add_neg]
private lemma bcStrictDom_iff (k : ℕ) (v : Fin k → ℤ) : (∀ i : Fin k, 0 < spSimpleCoroots k i ⬝ᵥ v) ↔ StrictAnti v ∧ ∀ i : Fin k, 0 < v i := by
  refine ⟨fun h => ?_, fun ⟨ha, hp⟩ i => by rw [spSimpleCoroots_dot]; split_ifs with h1; { have := ha (show i < ⟨i.1 + 1, h1⟩ from Nat.lt_succ_self i.1); omega }; { exact hp i }⟩
  have hsa : StrictAnti v := strictAnti_of_adj fun a b hab => by have hi := h a; rw [spSimpleCoroots_dot, dif_pos (by omega : a.1 + 1 < k)] at hi; rw [show b = ⟨a.1 + 1, by omega⟩ from Fin.ext (by dsimp; omega)]; omega
  refine ⟨hsa, fun i => ?_⟩; have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hlast : 0 < v ⟨k - 1, by omega⟩ := by have := h ⟨k - 1, by omega⟩; rw [spSimpleCoroots_dot, dif_neg (by dsimp; omega)] at this; exact this
  by_cases hi : i = ⟨k - 1, by omega⟩; { rwa [hi] }; { exact lt_trans hlast (hsa (lt_of_le_of_ne (Fin.le_def.mpr (by dsimp; omega)) hi)) }

/-- **All-Rank `Sp(k)` (`C_k`) and `SO(2k + 1)` (`B_k`) `CompactWeylData k` Instances** (`|W| = 2^k k!`). -/
def spCompactWeylData (k : ℕ) : CompactWeylData k where
  W := WeylBC k; action := weylBCMulAction k; smul_add := weylBC_smul_add k; sign := weylBCSign k; simpleCoroots := spSimpleCoroots k
  chamber_disjoint s₁ s₂ hs₁ hs₂ w hw := by
    obtain ⟨ha₁, hp₁⟩ := (bcStrictDom_iff k s₁).mp hs₁; obtain ⟨ha₂, hp₂⟩ := (bcStrictDom_iff k s₂).mp hs₂
    have heq : signedFreq k (weylBCEquiv k w) s₁ = signedFreq k (weylBCEquiv k 1) s₂ := by
      change signedFreq k (weylBCEquiv k w) s₁ = s₂ at hw; rw [hw]
      exact (funext fun i => by simp [signedFreq, weylBCEquiv, show (1 : WeylBC k).perm = 1 from rfl, show (1 : WeylBC k).flip = fun _ => false from rfl, Equiv.Perm.one_def]).symm
    obtain ⟨hs, hw'⟩ := signedFreq_injective ha₁ hp₁ ha₂ hp₂ heq; exact ⟨hs, (weylBCEquiv k).injective hw'⟩
theorem spCompactWeylData_isStrictDom {k : ℕ} {v : Fin k → ℤ} (ha : StrictAnti v) (hp : ∀ i, 0 < v i) : (spCompactWeylData k).IsStrictDom v := (bcStrictDom_iff k v).mpr ⟨ha, hp⟩
def soOddCompactWeylData (k : ℕ) : CompactWeylData k where
  W := WeylBC k; action := weylBCMulAction k; smul_add := weylBC_smul_add k; sign := weylBCSign k; simpleCoroots := soOddSimpleCoroots k
  chamber_disjoint s₁ s₂ hs₁ hs₂ w hw := by
    have hiff (v : Fin k → ℤ) (hv : ∀ i : Fin k, 0 < soOddSimpleCoroots k i ⬝ᵥ v) : ∀ i : Fin k, 0 < spSimpleCoroots k i ⬝ᵥ v := fun i => by
      have hi := hv i; by_cases hlt : i.1 + 1 < k; { rw [show soOddSimpleCoroots k i = spSimpleCoroots k i from funext fun j => by simp [soOddSimpleCoroots, hlt]] at hi; exact hi }
      · have hd : soOddSimpleCoroots k i ⬝ᵥ v = 2 * v i := by simp [dotProduct, show ∀ j : Fin k, soOddSimpleCoroots k i j * v j = if j = i then 2 * v j else 0 from fun j => by simp [soOddSimpleCoroots, hlt, Fin.ext_iff]]
        rw [hd] at hi; rw [spSimpleCoroots_dot, dif_neg hlt]; omega
    exact (spCompactWeylData k).chamber_disjoint s₁ s₂ (hiff s₁ hs₁) (hiff s₂ hs₂) w hw

abbrev WeylD (k : ℕ) := (weylBCFlipSign k).ker
private def weylDEquiv (k : ℕ) : WeylD k ≃ EvenSignedPerm k where
  toFun w := ⟨weylBCEquiv k w.1, (weylBCFlipSign_eq_one_iff k w.1).mp w.2⟩; invFun p := ⟨(weylBCEquiv k).symm p.1, (weylBCFlipSign_eq_one_iff k _).mpr p.2⟩
  left_inv w := Subtype.ext ((weylBCEquiv k).symm_apply_apply w.1); right_inv p := Subtype.ext ((weylBCEquiv k).apply_symm_apply p.1)
instance (k : ℕ) : Fintype (WeylD k) := Fintype.ofEquiv (EvenSignedPerm k) (weylDEquiv k).symm
private lemma weylD_eq_one_of_one (w : WeylD 1) : w = 1 := Subtype.ext <| WeylBC.ext (Subsingleton.elim _ _) <| funext fun i => by
  have hi : i = 0 := Subsingleton.elim i 0; subst hi; have hfl := w.2; change weylBCFlipSign 1 w.1 = 1 at hfl
  simp only [weylBCFlipSign, MonoidHom.coe_mk, OneHom.coe_mk, Fin.prod_univ_one] at hfl; cases hf : w.1.flip 0; { rfl }; { simp [hf] at hfl }
private def soEvenSimpleCoroots (k : ℕ) (i j : Fin k) : ℤ := if i.1 + 1 < k then spSimpleCoroots k i j else if 2 ≤ k then (if j.1 = k - 2 ∨ j.1 = k - 1 then 1 else 0) else if j.1 = 0 then 1 else 0
private lemma soEvenStrictDom_iff {k : ℕ} (hk : 2 ≤ k) (v : Fin k → ℤ) : (∀ i : Fin k, 0 < soEvenSimpleCoroots k i ⬝ᵥ v) ↔ IsDominantD k v := by
  have hlast_dot : soEvenSimpleCoroots k ⟨k - 1, by omega⟩ ⬝ᵥ v = v ⟨k - 2, by omega⟩ + v ⟨k - 1, by omega⟩ := by
    have ht (j : Fin k) : soEvenSimpleCoroots k ⟨k - 1, by omega⟩ j * v j = (if j = ⟨k - 2, by omega⟩ then v j else 0) + (if j = ⟨k - 1, by omega⟩ then v j else 0) := by
      unfold soEvenSimpleCoroots; simp only [show ¬(k - 1 + 1 < k) by omega, ↓reduceIte, hk]
      by_cases h1 : j = ⟨k - 2, by omega⟩; { subst h1; simp [Fin.ext_iff, show k - 2 ≠ k - 1 by omega] }
      · by_cases h2 : j = ⟨k - 1, by omega⟩; { subst h2; simp [h1] }; { simp [h1, h2, show j.1 ≠ k - 2 from fun h => h1 (Fin.ext h), show j.1 ≠ k - 1 from fun h => h2 (Fin.ext h)] }
    simp [dotProduct, ht, Finset.sum_add_distrib]
  refine ⟨fun h => ?_, fun h i => ?_⟩
  · have hsa : StrictAnti v := strictAnti_of_adj fun a b hab => by
      have hi := h a; rw [show soEvenSimpleCoroots k a = spSimpleCoroots k a from funext fun j => by simp [soEvenSimpleCoroots, show a.1 + 1 < k by omega], spSimpleCoroots_dot, dif_pos (by omega : a.1 + 1 < k)] at hi; rw [show b = ⟨a.1 + 1, by omega⟩ from Fin.ext (by dsimp; omega)]; omega
    have hsum : 0 < v ⟨k - 2, by omega⟩ + v ⟨k - 1, by omega⟩ := by rw [← hlast_dot]; exact h ⟨k - 1, by omega⟩
    have hgt : v ⟨k - 1, by omega⟩ < v ⟨k - 2, by omega⟩ := hsa (Fin.lt_def.mpr (by dsimp; omega))
    intro i j hij; by_cases hj : j = ⟨k - 1, by omega⟩
    · have hile : v ⟨k - 2, by omega⟩ ≤ v i := by by_cases hi : i = ⟨k - 2, by omega⟩; { rw [hi] }; { exact le_of_lt (hsa (Fin.lt_def.mpr (by have hij' := Fin.lt_def.mp hij; have hi' : i.1 ≠ k - 2 := fun h => hi (Fin.ext h); rw [hj] at hij'; dsimp at *; omega))) }
      rw [hj]; exact lt_of_lt_of_le (abs_lt.mpr ⟨by omega, hgt⟩) hile
    · have hle : v ⟨k - 2, by omega⟩ ≤ v j := by by_cases h2 : j = ⟨k - 2, by omega⟩; { rw [h2] }; { exact le_of_lt (hsa (Fin.lt_def.mpr (by have : j.1 ≠ k - 1 := fun h => hj (Fin.ext h); have : j.1 ≠ k - 2 := fun h => h2 (Fin.ext h); dsimp; omega))) }
      rw [abs_of_pos (by omega : 0 < v j)]; exact hsa hij
  · by_cases hlt : i.1 + 1 < k
    · rw [show soEvenSimpleCoroots k i = spSimpleCoroots k i from funext fun j => by simp [soEvenSimpleCoroots, hlt], spSimpleCoroots_dot, dif_pos hlt]; have := h i ⟨i.1 + 1, hlt⟩ (Nat.lt_succ_self i.1); have := le_abs_self (v ⟨i.1 + 1, hlt⟩); omega
    · rw [show i = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp; omega), hlast_dot]; have := h ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega)); have := neg_le_abs (v ⟨k - 1, by omega⟩); omega

/-- **All-Rank `SO(2k)` (`D_k`) `CompactWeylData k` Instance** (`|W(D_k)| = 2^{k-1} k!`, `k ≥ 1`). -/
def soEvenCompactWeylData (k : ℕ) (hk : 1 ≤ k) : CompactWeylData k where
  W := WeylD k; action := MulAction.compHom (Fin k → ℤ) (weylBCFlipSign k).ker.subtype; smul_add w x y := weylBC_smul_add k w.1 x y; sign := (weylBCSign k).comp (weylBCFlipSign k).ker.subtype; simpleCoroots := soEvenSimpleCoroots k
  chamber_disjoint s₁ s₂ hs₁ hs₂ w hw := by
    by_cases hk2 : 2 ≤ k
    · have heq : signedFreq k (weylDEquiv k w).1 s₁ = signedFreq k (weylDEquiv k 1).1 s₂ := by
        change signedFreq k (weylBCEquiv k w.1) s₁ = s₂ at hw; change signedFreq k (weylBCEquiv k w.1) s₁ = signedFreq k (weylBCEquiv k 1) s₂; rw [hw]
        exact (funext fun i => by simp [signedFreq, weylBCEquiv, show (1 : WeylBC k).perm = 1 from rfl, show (1 : WeylBC k).flip = fun _ => false from rfl, Equiv.Perm.one_def]).symm
      obtain ⟨hs, hw'⟩ := evenSignedFreq_injective ((soEvenStrictDom_iff hk2 s₁).mp hs₁) ((soEvenStrictDom_iff hk2 s₂).mp hs₂) heq; exact ⟨hs, (weylDEquiv k).injective hw'⟩
    · have hk1 : k = 1 := by omega
      subst hk1; have hw1 := weylD_eq_one_of_one w; subst hw1; exact ⟨(one_smul (WeylD 1) s₁).symm.trans hw, rfl⟩

private lemma signedSum_mul_cosSum {k : ℕ} {W : Type*} [Fintype W] (toSP : W → SignedPerm k) (sgn : W → ℤ) (p : ℤ) (v : Fin k → ℤ) (θ : Fin k → ℝ) :
    (∑ w : W, (sgn w : ℂ) * ∏ j : Fin k, eI (signedFreq k (toSP w) v j) (θ j)) * (∑ i : Fin k, (eI p (θ i) + eI (-p) (θ i))) =
    ∑ r : Fin k, ((∑ w : W, (sgn w : ℂ) * ∏ j : Fin k, eI (signedFreq k (toSP w) (Function.update v r (v r + p)) j) (θ j)) + (∑ w : W, (sgn w : ℂ) * ∏ j : Fin k, eI (signedFreq k (toSP w) (Function.update v r (v r - p)) j) (θ j))) := by
  rw [Finset.sum_mul]
  have hstep (w : W) : (sgn w : ℂ) * (∏ j : Fin k, eI (signedFreq k (toSP w) v j) (θ j)) * (∑ i : Fin k, (eI p (θ i) + eI (-p) (θ i))) =
      ∑ r : Fin k, (sgn w : ℂ) * ((∏ j : Fin k, eI (signedFreq k (toSP w) (Function.update v r (v r + p)) j) (θ j)) + (∏ j : Fin k, eI (signedFreq k (toSP w) (Function.update v r (v r - p)) j) (θ j))) := by
    rw [Finset.mul_sum, ← Equiv.sum_comp (toSP w).1.symm]; refine Finset.sum_congr rfl fun r _ => ?_; set i0 := (toSP w).1.symm r
    have hsp (v' : Fin k → ℤ) : (∏ j : Fin k, eI (signedFreq k (toSP w) v' j) (θ j)) = eI (signedFreq k (toSP w) v' i0) (θ i0) * ∏ j ∈ Finset.univ.erase i0, eI (signedFreq k (toSP w) v' j) (θ j) := (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)).symm
    have her (c : ℤ) : (∏ j ∈ Finset.univ.erase i0, eI (signedFreq k (toSP w) (Function.update v r c) j) (θ j)) = ∏ j ∈ Finset.univ.erase i0, eI (signedFreq k (toSP w) v j) (θ j) := Finset.prod_congr rfl fun j hj => by have hne : (toSP w).1 j ≠ r := fun h => (Finset.mem_erase.mp hj).1 (by simp [i0, ← h]); simp [signedFreq, Function.update_of_ne hne]
    have hone : eI (signedFreq k (toSP w) v i0) (θ i0) * (eI p (θ i0) + eI (-p) (θ i0)) = eI (signedFreq k (toSP w) (Function.update v r (v r + p)) i0) (θ i0) + eI (signedFreq k (toSP w) (Function.update v r (v r - p)) i0) (θ i0) := by
      have hi0 : (toSP w).1 i0 = r := (toSP w).1.apply_symm_apply r; rw [mul_add, eI_mul, eI_mul]
      cases hb : (toSP w).2 i0; { simp [signedFreq, hb, hi0, ← sub_eq_add_neg] }; { simp only [signedFreq, hb, ↓reduceIte, hi0, Function.update_self]; rw [show -v r + p = -(v r - p) by ring, show -v r + -p = -(v r + p) by ring, add_comm] }
    rw [hsp v, hsp (Function.update v r (v r + p)), hsp (Function.update v r (v r - p)), her, her]; linear_combination (sgn w : ℂ) * (∏ j ∈ Finset.univ.erase i0, eI (signedFreq k (toSP w) v j) (θ j)) * hone
  simp_rw [hstep, mul_add]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib
private lemma update_eq_ite0 {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℤ) (c : ℤ) : Function.update f ⟨0, hk⟩ c = fun j => if j.1 = 0 then c else f j :=
  funext fun j => by by_cases hj : j = ⟨0, hk⟩; { subst hj; simp }; { simp [hj, show j.1 ≠ 0 from fun h => hj (Fin.ext h)] }

/-! ### 3. All-Rank `Sp(k)` (`C_k`) Torus, Weyl Orthogonality, Parity, Pieri Rule, and Concrete Bridges -/

/-- Maximal torus `T^k ⊂ Sp(k)` with eigenvalues `(e^{iθ₁}, …, e^{iθ_k}, e^{-iθ₁}, …, e^{-iθ_k})`. -/
def spTorusDiag (k : ℕ) (θ : Fin k → ℝ) : Fin k ⊕ Fin k → ℂ | Sum.inl i => eI 1 (θ i) | Sum.inr i => eI (-1) (θ i)
def spTorus (k : ℕ) (θ : Fin k → ℝ) : CompactSp k :=
  ⟨⟨Matrix.diagonal (spTorusDiag k θ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, show (Matrix.diagonal (spTorusDiag k θ))ᴴ = Matrix.diagonal (fun x => star (spTorusDiag k θ x)) from by ext x y; by_cases h : x = y; { subst h; simp [Matrix.conjTranspose, Matrix.diagonal] }; { simp [Matrix.conjTranspose, Matrix.diagonal, h, Ne.symm h] },
      Matrix.diagonal_mul_diagonal, show (fun x => spTorusDiag k θ x * star (spTorusDiag k θ x)) = fun _ => 1 from funext fun x => by rcases x with i | i <;> (simp only [spTorusDiag, star_eI, eI_mul]; simp [eI]), Matrix.diagonal_one]⟩,
   by
    rw [Matrix.diagonal_transpose]; ext x y; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    have h1 (t : ℝ) : eI 1 t * eI (-1) t = 1 := by rw [eI_mul]; simp [eI]
    have h2 (t : ℝ) : eI (-1) t * eI 1 t = 1 := by rw [eI_mul]; simp [eI]
    rcases x with i | i <;> rcases y with j | j
    · simp [Matrix.J]
    · by_cases h : i = j; { subst h; simp [Matrix.J, spTorusDiag, h1] }; { simp [Matrix.J, Matrix.one_apply_ne h] }
    · by_cases h : i = j; { subst h; simp [Matrix.J, spTorusDiag, h2] }; { simp [Matrix.J, Matrix.one_apply_ne h] }
    · simp [Matrix.J]⟩
lemma spTorus_trace (k : ℕ) (θ : Fin k → ℝ) : (spTorus k θ).1.1.trace = ∑ i : Fin k, (eI 1 (θ i) + eI (-1) (θ i)) := by simp [spTorus, spTorusDiag, Matrix.trace, Fintype.sum_sum_type, Finset.sum_add_distrib]
lemma spTorus_sq_trace (k : ℕ) (θ : Fin k → ℝ) : ((spTorus k θ).1.1 * (spTorus k θ).1.1).trace = ∑ i : Fin k, (eI 2 (θ i) + eI (-2) (θ i)) := by
  change (Matrix.diagonal (spTorusDiag k θ) * Matrix.diagonal (spTorusDiag k θ)).trace = _; rw [Matrix.diagonal_mul_diagonal]; simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Fintype.sum_sum_type, spTorusDiag, eI_mul, Finset.sum_add_distrib]; rfl

/-- Trivial representation, `W(C_k)` alternating sum, denominator, and low weights of `Sp(k)`. -/
def spTrivRep (k : ℕ) : CompactSp k →* Module.End ℂ ℂ where toFun _ := LinearMap.id; map_one' := rfl; map_mul' _ _ := rfl
def spAlt (k : ℕ) (m : Fin k → ℤ) (θ : Fin k → ℝ) : ℂ := ∑ w : SignedPerm k, (signedPermSign w : ℂ) * ∏ i : Fin k, Complex.exp ((signedFreq k w m i : ℂ) * (θ i : ℂ) * Complex.I)
def spWeylAlt (k : ℕ) (s : Fin k → ℕ) (θ : Fin k → ℝ) : ℂ := spAlt k (fun i => (s i : ℤ)) θ
def spRhoWeight (k : ℕ) (i : Fin k) : ℕ := k - i.1
def spFundWeight (k : ℕ) (i : Fin k) : ℕ := if i.1 = 0 then k + 1 else k - i.1
def spAdjWeight (k : ℕ) (i : Fin k) : ℕ := if i.1 = 0 then k + 2 else k - i.1
def spWeylDenom (k : ℕ) (θ : Fin k → ℝ) : ℂ := spWeylAlt k (spRhoWeight k) θ
theorem spAlt_eq_det (k : ℕ) (m : Fin k → ℤ) (θ : Fin k → ℝ) : spAlt k m θ = Matrix.det (Matrix.of fun i j : Fin k => eI (m j) (θ i) - eI (-m j) (θ i)) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]; unfold spAlt; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun σ _ => ?_
  have hr (i : Fin k) : eI (m (σ i)) (θ i) - eI (-m (σ i)) (θ i) = ∑ b : Bool, (if b then (-1 : ℂ) else 1) * eI (if b then -m (σ i) else m (σ i)) (θ i) := by rw [Fintype.sum_bool]; simp; ring
  simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul, hr, Fintype.prod_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ε _ => ?_
  simp only [signedPermSign, signedFreq, Int.cast_mul, Int.cast_prod, Int.cast_ite, Int.cast_neg, Int.cast_one, Finset.prod_mul_distrib, mul_assoc]; congr 2; exact Finset.prod_congr rfl fun x _ => by cases ε x <;> simp [eI, mul_assoc]
private lemma spAlt_eq_zero_of_eq {k : ℕ} {m : Fin k → ℤ} {r₁ r₂ : Fin k} (hne : r₁ ≠ r₂) (h : m r₁ = m r₂) (θ : Fin k → ℝ) : spAlt k m θ = 0 := by rw [spAlt_eq_det]; exact Matrix.det_zero_of_column_eq hne fun i => by simp [h]
private lemma spAlt_update_eq_zero {k : ℕ} {m : Fin k → ℤ} {r j : Fin k} {c : ℤ} (hne : j ≠ r) (h : m j = c) (θ : Fin k → ℝ) : spAlt k (Function.update m r c) θ = 0 := spAlt_eq_zero_of_eq hne (by simp [Function.update_of_ne hne, h]) θ
private lemma spAlt_eq_zero_of_zero {k : ℕ} {m : Fin k → ℤ} {r : Fin k} (hz : m r = 0) (θ : Fin k → ℝ) : spAlt k m θ = 0 := by rw [spAlt_eq_det]; exact Matrix.det_eq_zero_of_column_eq_zero r fun i => by simp [hz]
private lemma spAlt_neg_at (k : ℕ) (m : Fin k → ℤ) (r : Fin k) (θ : Fin k → ℝ) : spAlt k (Function.update m r (-m r)) θ = -spAlt k m θ := by
  rw [spAlt_eq_det, spAlt_eq_det]; let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => eI (m j) (θ i) - eI (-m j) (θ i)
  have hcol : Matrix.of (fun i j : Fin k => eI (Function.update m r (-m r) j) (θ i) - eI (-Function.update m r (-m r) j) (θ i)) = M.updateCol r ((-1 : ℂ) • fun i => M i r) := by ext i j; by_cases hj : j = r; { subst hj; simp [M] }; { simp [M, hj] }
  rw [hcol, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]; simp [M]
private lemma spAlt_swap (k : ℕ) (m : Fin k → ℤ) {r₁ r₂ : Fin k} (hne : r₁ ≠ r₂) (θ : Fin k → ℝ) : spAlt k (m ∘ Equiv.swap r₁ r₂) θ = -spAlt k m θ := by
  rw [spAlt_eq_det, spAlt_eq_det]; let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => eI (m j) (θ i) - eI (-m j) (θ i)
  rw [show Matrix.of (fun i j : Fin k => eI ((m ∘ Equiv.swap r₁ r₂) j) (θ i) - eI (-(m ∘ Equiv.swap r₁ r₂) j) (θ i)) = M.submatrix id (Equiv.swap r₁ r₂) from rfl, Matrix.det_permute', Equiv.Perm.sign_swap hne]; simp [M]
private lemma spAlt_mul_cosSum (k : ℕ) (p : ℤ) (m : Fin k → ℤ) (θ : Fin k → ℝ) : spAlt k m θ * (∑ i : Fin k, (eI p (θ i) + eI (-p) (θ i))) = ∑ r : Fin k, (spAlt k (Function.update m r (m r + p)) θ + spAlt k (Function.update m r (m r - p)) θ) := signedSum_mul_cosSum id signedPermSign p m θ

/-- Exact identification `spAlt k m θ = weylAlt (spCompactWeylData k) m θ`. -/
theorem spAlt_eq_weylAlt (k : ℕ) (m : Fin k → ℤ) (θ : Fin k → ℝ) : spAlt k m θ = weylAlt (spCompactWeylData k) m θ := by
  unfold spAlt weylAlt; refine Fintype.sum_equiv (weylBCEquiv k).symm _ _ fun p => ?_; change (signedPermSign p : ℂ) * _ = ((weylBCSign k ((weylBCEquiv k).symm p) : ℤ) : ℂ) * torusChar k (signedFreq k (weylBCEquiv k ((weylBCEquiv k).symm p)) m) θ; rw [weylBCSign_eq, Equiv.apply_symm_apply]; rfl

/-- **Exact All-Rank `k`-D `Sp(k)` Weyl-Measure Orthogonality**, derived from `compact_weylAlt_orthogonality (spCompactWeylData k)`. -/
theorem sp_weylAlt_orthogonality (k : ℕ) (s₁ s₂ : Fin k → ℕ) (hs₁ : StrictAnti s₁) (hp₁ : ∀ i, 1 ≤ s₁ i) (hs₂ : StrictAnti s₂) (hp₂ : ∀ i, 1 ≤ s₂ i) :
    ((1 : ℂ) / ((2 ^ k * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k)) * torusInt k (fun θ => spWeylAlt k s₁ θ * star (spWeylAlt k s₂ θ)) = if s₁ = s₂ then 1 else 0 := by
  have hcard : (Fintype.card (spCompactWeylData k).W : ℂ) = (2 ^ k * k.factorial : ℂ) := by change (Fintype.card (WeylBC k) : ℂ) = _; rw [Fintype.card_congr (weylBCEquiv k), card_signedPerm]; push_cast; rfl
  simp_rw [spWeylAlt, spAlt_eq_weylAlt]; rw [← hcard, compact_weylAlt_orthogonality (spCompactWeylData k) (spCompactWeylData_isStrictDom (fun _ _ hij => Int.ofNat_lt.mpr (hs₁ hij)) fun i => Nat.cast_pos.mpr (hp₁ i)) (spCompactWeylData_isStrictDom (fun _ _ hij => Int.ofNat_lt.mpr (hs₂ hij)) fun i => Nat.cast_pos.mpr (hp₂ i))]
  simp [show (fun i => (s₁ i : ℤ)) = (fun i => (s₂ i : ℤ)) ↔ s₁ = s₂ from ⟨fun h => funext fun i => Int.ofNat.inj (congrFun h i), fun h => by subst h; rfl⟩]

/-- Exact all-rank `ℤ₂` center shift on `spWeylAlt k s` and induced character parity `(-1)^{∑ (s_i - ρ_i)}`. -/
theorem spWeylAlt_shift_pi (k : ℕ) (s : Fin k → ℕ) (θ : Fin k → ℝ) : spWeylAlt k s (fun i => θ i + Real.pi) = (-1 : ℂ) ^ (∑ i : Fin k, s i) * spWeylAlt k s θ := by
  unfold spWeylAlt spAlt; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
  have hp : (∏ i : Fin k, eI (signedFreq k w (fun j => (s j : ℤ)) i) (θ i + Real.pi)) = (-1 : ℂ) ^ (∑ j : Fin k, s j) * ∏ i : Fin k, eI (signedFreq k w (fun j => (s j : ℤ)) i) (θ i) := by
    simp_rw [eI_add, Finset.prod_mul_distrib, mul_comm (∏ i, eI _ (θ i))]; congr 1
    simp_rw [show ∀ i : Fin k, eI (signedFreq k w (fun j => (s j : ℤ)) i) Real.pi = (-1 : ℂ) ^ (s (w.1 i)) from fun i => by rw [eI_pi]; cases hb : w.2 i <;> simp [signedFreq, hb, ← inv_pow]]
    rw [Equiv.prod_comp w.1 (fun j => (-1 : ℂ) ^ (s j)), Finset.prod_pow_eq_pow_sum]
  rw [hp]; ring
theorem spChar_shift_pi_of_weylAlt (k : ℕ) (s : Fin k → ℕ) (hle : ∀ i : Fin k, k - i.1 ≤ s i) (f : (Fin k → ℝ) → ℂ)
    (hf : ∀ θ, spWeylDenom k θ * f θ = spWeylAlt k s θ) (θ : Fin k → ℝ) : spWeylDenom k θ * f (fun i => θ i + Real.pi) = (-1 : ℂ) ^ (∑ i : Fin k, (s i - (k - i.1))) * spWeylAlt k s θ := by
  have h1 := hf (fun i => θ i + Real.pi); rw [spWeylDenom, spWeylAlt_shift_pi, spWeylAlt_shift_pi] at h1
  have hsum : ∑ i : Fin k, s i = (∑ i : Fin k, (s i - (k - i.1))) + ∑ i : Fin k, spRhoWeight k i := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (Nat.sub_add_cancel (hle i)).symm
  have hsq : (-1 : ℂ) ^ (∑ i : Fin k, spRhoWeight k i) * (-1 : ℂ) ^ (∑ i : Fin k, spRhoWeight k i) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hmul := congrArg (fun z : ℂ => (-1 : ℂ) ^ (∑ i : Fin k, spRhoWeight k i) * z) h1; rw [← mul_assoc, ← mul_assoc, hsq, one_mul, hsum, pow_add] at hmul
  rw [spWeylDenom, hmul]; linear_combination ((-1 : ℂ) ^ (∑ i : Fin k, (s i - (k - i.1))) * spWeylAlt k s θ) * hsq

/-- **All-Rank `Sp(k)` Fundamental `2k`-Pieri Rule** on `spWeylAlt k s`. -/
theorem sp_fund_pieri_weylAlt (k : ℕ) (s : Fin k → ℕ) (hs : StrictAnti s) (hp : ∀ i, 1 ≤ s i) (θ : Fin k → ℝ) :
    spWeylAlt k s θ * groupChar (spFundGroupRep k) (spTorus k θ) =
      ∑ r : Fin k, ((if StrictAnti (Function.update s r (s r + 1)) then spWeylAlt k (Function.update s r (s r + 1)) θ else 0) +
        (if StrictAnti (Function.update s r (s r - 1)) ∧ 2 ≤ s r then spWeylAlt k (Function.update s r (s r - 1)) θ else 0)) := by
  rw [groupChar, char_spFundGroupRep, spTorus_trace, spWeylAlt, spAlt_mul_cosSum k 1]; refine Finset.sum_congr rfl fun r _ => congrArg₂ (· + ·) ?_ ?_
  · by_cases h : StrictAnti (Function.update s r (s r + 1))
    · rw [if_pos h]; unfold spWeylAlt; congr 1; funext j; by_cases hj : j = r <;> simp [hj]
    · rw [if_neg h]; simp only [StrictAnti, not_forall, not_lt] at h; obtain ⟨i, j, hij, hle⟩ := h; have hne : i ≠ j := ne_of_lt hij
      by_cases hir : i = r; { subst hir; have := hs hij; simp [Function.update_of_ne hne.symm] at hle; omega }
      · by_cases hjr : j = r; { subst hjr; simp only [Function.update_of_ne hir, Function.update_self] at hle; exact spAlt_update_eq_zero hne (by have := hs hij; omega) θ }
        · simp only [Function.update_of_ne hir, Function.update_of_ne hjr] at hle; exact absurd (hs hij) (not_lt_of_ge hle)
  · by_cases h : StrictAnti (Function.update s r (s r - 1)) ∧ 2 ≤ s r
    · rw [if_pos h]; unfold spWeylAlt; congr 1; funext j; by_cases hj : j = r; { subst hj; simp [Int.ofNat_sub (by omega : 1 ≤ s j)] }; { simp [hj] }
    · rw [if_neg h]; by_cases h2 : 2 ≤ s r
      · have hns : ¬ StrictAnti (Function.update s r (s r - 1)) := fun hsa => h ⟨hsa, h2⟩
        simp only [StrictAnti, not_forall, not_lt] at hns; obtain ⟨i, j, hij, hle⟩ := hns; have hne : i ≠ j := ne_of_lt hij
        by_cases hir : i = r; { subst hir; simp only [Function.update_self, Function.update_of_ne hne.symm] at hle; exact spAlt_update_eq_zero hne.symm (by have := hs hij; omega) θ }
        · by_cases hjr : j = r; { subst hjr; simp only [Function.update_of_ne hir, Function.update_self] at hle; have := hs hij; omega }; { simp only [Function.update_of_ne hir, Function.update_of_ne hjr] at hle; exact absurd (hs hij) (not_lt_of_ge hle) }
      · exact spAlt_eq_zero_of_zero (r := r) (by have := hp r; simp [show s r = 1 by omega]) θ

private lemma spRhoWeight_sa (k : ℕ) : StrictAnti (spRhoWeight k) := fun _ _ _ => by unfold spRhoWeight; omega
private lemma spRhoWeight_pos (k : ℕ) (i : Fin k) : 1 ≤ spRhoWeight k i := by unfold spRhoWeight; omega
private lemma spFundWeight_sa (k : ℕ) : StrictAnti (spFundWeight k) := fun _ _ _ => by unfold spFundWeight; split_ifs <;> omega
private lemma spFundWeight_pos (k : ℕ) (i : Fin k) : 1 ≤ spFundWeight k i := by unfold spFundWeight; split_ifs <;> omega
private lemma spAdjWeight_sa (k : ℕ) : StrictAnti (spAdjWeight k) := fun _ _ _ => by unfold spAdjWeight; split_ifs <;> omega
private lemma spAdjWeight_pos (k : ℕ) (i : Fin k) : 1 ≤ spAdjWeight k i := by unfold spAdjWeight; split_ifs <;> omega
private lemma sum_ite_two {k : ℕ} (hk : 1 ≤ k) (a : ℂ) (b : 2 ≤ k → ℂ) :
    (∑ r : Fin k, if r = ⟨0, hk⟩ then a else if h2 : 2 ≤ k ∧ r.1 = 1 then b h2.1 else 0) = a + (if h2 : 2 ≤ k then b h2 else 0) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hk⟩ : Fin k)), if_pos rfl]; congr 1
  by_cases h2 : 2 ≤ k
  · rw [dif_pos h2, Finset.sum_eq_single (⟨1, h2⟩ : Fin k)]; { rw [if_neg (by simp [Fin.ext_iff]), dif_pos ⟨h2, rfl⟩] }
    · intro r hr hne; rw [if_neg (Finset.mem_erase.mp hr).1, dif_neg (fun hc => hne (Fin.ext hc.2))]
    · intro h; exact absurd (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩) h
  · rw [dif_neg h2]; exact Finset.sum_eq_zero fun r hr => by rw [if_neg (Finset.mem_erase.mp hr).1, dif_neg (fun hc => h2 hc.1)]

/-- Exact all-rank (`k ≥ 1`) Weyl-character bridges for concrete `CompactSp k` representations `1`, `2k`, and `adj`. -/
theorem sp_concrete_weylAlt_bridges (k : ℕ) (hk : 1 ≤ k) (θ : Fin k → ℝ) :
    spWeylDenom k θ * groupChar (spTrivRep k) (spTorus k θ) = spWeylAlt k (spRhoWeight k) θ ∧
    spWeylDenom k θ * groupChar (spFundGroupRep k) (spTorus k θ) = spWeylAlt k (spFundWeight k) θ ∧
    spWeylDenom k θ * groupChar (spAdjGroupRep k) (spTorus k θ) = spWeylAlt k (spAdjWeight k) θ := by
  let i0 : Fin k := ⟨0, hk⟩; let ilast : Fin k := ⟨k - 1, by omega⟩; let m0 : Fin k → ℤ := fun i => (spRhoWeight k i : ℤ); let mf : Fin k → ℤ := fun i => (spFundWeight k i : ℤ)
  let alt2 : ℂ := if h2 : 2 ≤ k then spAlt k (Function.update mf ⟨1, h2⟩ (mf ⟨1, h2⟩ + 1)) θ else 0
  have hfund : spWeylDenom k θ * groupChar (spFundGroupRep k) (spTorus k θ) = spWeylAlt k (spFundWeight k) θ := by
    rw [groupChar, char_spFundGroupRep, spTorus_trace, spWeylDenom, spWeylAlt, spAlt_mul_cosSum k 1]
    have ht (r : Fin k) : spAlt k (Function.update m0 r (m0 r + 1)) θ + spAlt k (Function.update m0 r (m0 r - 1)) θ = if r = i0 then spWeylAlt k (spFundWeight k) θ else 0 := by
      have hm : spAlt k (Function.update m0 r (m0 r - 1)) θ = 0 := by by_cases hlt : r.1 + 1 < k; { exact spAlt_update_eq_zero (j := ⟨r.1 + 1, hlt⟩) (by simp [Fin.ext_iff]) (by simp [m0, spRhoWeight]; omega) θ }; { exact spAlt_eq_zero_of_zero (r := r) (by simp [m0, spRhoWeight]; omega) θ }
      rw [hm, add_zero]; by_cases hr : r = i0
      · subst hr; rw [if_pos rfl, update_eq_ite0 hk]; unfold spWeylAlt; congr 1; funext j; split_ifs <;> simp [m0, spFundWeight, spRhoWeight, i0, *]
      · rw [if_neg hr]; have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h); exact spAlt_update_eq_zero (j := ⟨r.1 - 1, by omega⟩) (by simp [Fin.ext_iff]; omega) (by simp [m0, spRhoWeight]; omega) θ
    rw [Finset.sum_congr rfl fun r _ => ht r]; simp
  refine ⟨by simp [groupChar, spTrivRep, spWeylDenom], hfund, ?_⟩
  have hsq : spWeylDenom k θ * (groupChar (spFundGroupRep k) (spTorus k θ)) ^ 2 = spWeylAlt k (spAdjWeight k) θ + spWeylDenom k θ + alt2 := by
    rw [sq, ← mul_assoc, hfund, groupChar, char_spFundGroupRep, spTorus_trace, spWeylAlt, spAlt_mul_cosSum k 1, Finset.sum_add_distrib]
    have hp (r : Fin k) : spAlt k (Function.update mf r (mf r + 1)) θ = if r = i0 then spWeylAlt k (spAdjWeight k) θ else if h2 : 2 ≤ k ∧ r.1 = 1 then spAlt k (Function.update mf ⟨1, h2.1⟩ (mf ⟨1, h2.1⟩ + 1)) θ else 0 := by
      by_cases hr : r = i0; { subst hr; rw [if_pos rfl, update_eq_ite0 hk]; unfold spWeylAlt; congr 1; funext j; split_ifs; { simp [mf, spAdjWeight, spFundWeight, i0, *]; ring }; { simp [mf, spAdjWeight, spFundWeight, *] } }
      · rw [if_neg hr]; by_cases hr1 : 2 ≤ k ∧ r.1 = 1; { obtain ⟨h2, hr1'⟩ := hr1; rw [dif_pos ⟨h2, hr1'⟩]; simp only [show r = ⟨1, h2⟩ from Fin.ext hr1'] }
        · rw [dif_neg hr1]; have hr2 : 2 ≤ r.1 := by have : r.1 ≠ 0 := fun h => hr (Fin.ext h); omega
          exact spAlt_update_eq_zero (j := ⟨r.1 - 1, by omega⟩) (by simp [Fin.ext_iff]; omega) (by simp [mf, spFundWeight, show r.1 - 1 ≠ 0 by omega, show r.1 ≠ 0 by omega]; omega) θ
    have hm (r : Fin k) : spAlt k (Function.update mf r (mf r - 1)) θ = if r = i0 then spWeylDenom k θ else 0 := by
      by_cases hr : r = i0; { subst hr; rw [if_pos rfl, update_eq_ite0 hk]; unfold spWeylDenom spWeylAlt; congr 1; funext j; split_ifs <;> simp [mf, spFundWeight, spRhoWeight, i0, *] }
      · rw [if_neg hr]; have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h); by_cases hlt : r.1 + 1 < k; { exact spAlt_update_eq_zero (j := ⟨r.1 + 1, hlt⟩) (by simp [Fin.ext_iff]) (by simp [mf, spFundWeight, hr0]; omega) θ }; { exact spAlt_eq_zero_of_zero (r := r) (by simp [mf, spFundWeight, hr0]; omega) θ }
    rw [Finset.sum_congr rfl fun r _ => hp r, Finset.sum_congr rfl fun r _ => hm r, sum_ite_two hk (spWeylAlt k (spAdjWeight k) θ) (fun h2 => spAlt k (Function.update mf ⟨1, h2⟩ (mf ⟨1, h2⟩ + 1)) θ)]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, alt2]; ring
  have htr2 : spWeylDenom k θ * ((spTorus k θ).1.1 * (spTorus k θ).1.1).trace = spWeylAlt k (spAdjWeight k) θ - spWeylDenom k θ - alt2 := by
    rw [spTorus_sq_trace, spWeylDenom, spWeylAlt, spAlt_mul_cosSum k 2, Finset.sum_add_distrib]
    have hp (r : Fin k) : spAlt k (Function.update m0 r (m0 r + 2)) θ = if r = i0 then spWeylAlt k (spAdjWeight k) θ else if h2 : 2 ≤ k ∧ r.1 = 1 then -spAlt k (Function.update mf ⟨1, h2.1⟩ (mf ⟨1, h2.1⟩ + 1)) θ else 0 := by
      by_cases hr : r = i0; { subst hr; rw [if_pos rfl, update_eq_ite0 hk]; unfold spWeylAlt; congr 1; funext j; split_ifs <;> simp [m0, spAdjWeight, spRhoWeight, i0, *] }
      · rw [if_neg hr]; by_cases hr1 : 2 ≤ k ∧ r.1 = 1
        · obtain ⟨h2, hr1'⟩ := hr1; rw [dif_pos ⟨h2, hr1'⟩]; simp only [show r = ⟨1, h2⟩ from Fin.ext hr1']
          have hswap : Function.update m0 ⟨1, h2⟩ (m0 ⟨1, h2⟩ + 2) = Function.update mf ⟨1, h2⟩ (mf ⟨1, h2⟩ + 1) ∘ Equiv.swap i0 ⟨1, h2⟩ := funext fun j => by
            by_cases hj0 : j = i0; { subst hj0; simp [Equiv.swap_apply_left, m0, mf, spRhoWeight, spFundWeight, i0] }; · by_cases hj1 : j = ⟨1, h2⟩; { subst hj1; simp [Equiv.swap_apply_right, m0, mf, spRhoWeight, spFundWeight, i0]; omega }; { simp [hj0, hj1, show j.1 ≠ 0 from fun h => hj0 (Fin.ext h), Equiv.swap_apply_of_ne_of_ne, m0, mf, spRhoWeight, spFundWeight] }
          rw [hswap, spAlt_swap k _ (show i0 ≠ ⟨1, h2⟩ from by simp [Fin.ext_iff, i0])]
        · rw [dif_neg hr1]; have hr2 : 2 ≤ r.1 := by have : r.1 ≠ 0 := fun h => hr (Fin.ext h); omega
          exact spAlt_update_eq_zero (j := ⟨r.1 - 2, by omega⟩) (by simp [Fin.ext_iff]; omega) (by simp [m0, spRhoWeight]; omega) θ
    have hm (r : Fin k) : spAlt k (Function.update m0 r (m0 r - 2)) θ = if r = ilast then -spWeylDenom k θ else 0 := by
      by_cases hrl : r = ilast; { subst hrl; rw [if_pos rfl, show Function.update m0 ilast (m0 ilast - 2) = Function.update m0 ilast (-m0 ilast) by congr 1; simp [m0, spRhoWeight, ilast]; omega, spAlt_neg_at]; rfl }
      · rw [if_neg hrl]; have hlt : r.1 < k - 1 := by have : r.1 ≠ k - 1 := fun h => hrl (Fin.ext h); omega
        by_cases h2 : r.1 + 2 < k; { exact spAlt_update_eq_zero (j := ⟨r.1 + 2, h2⟩) (by simp [Fin.ext_iff]) (by simp [m0, spRhoWeight]; omega) θ }; { exact spAlt_eq_zero_of_zero (r := r) (by simp [m0, spRhoWeight]; omega) θ }
    rw [Finset.sum_congr rfl fun r _ => hp r, Finset.sum_congr rfl fun r _ => hm r, sum_ite_two hk (spWeylAlt k (spAdjWeight k) θ) (fun h2 => -spAlt k (Function.update mf ⟨1, h2⟩ (mf ⟨1, h2⟩ + 1)) θ)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, spWeylDenom, spWeylAlt]; by_cases h2 : 2 ≤ k <;> simp [alt2, h2] <;> ring
  rw [groupChar, char_spAdjGroupRep, show (spTorus k θ).1.1.trace = groupChar (spFundGroupRep k) (spTorus k θ) from (char_spFundGroupRep k (spTorus k θ)).symm]; linear_combination (hsq + htr2) / 2

/-- All-rank `k`-D `Sp(k)` Weyl inner product and `{1, 2k, adj}` orthonormality for every `k ≥ 1`. -/
def spWeylInner (k : ℕ) (f g : (Fin k → ℝ) → ℂ) : ℂ := ((1 : ℂ) / ((2 ^ k * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k)) * torusInt k (fun θ => f θ * star (g θ) * ((‖spWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))
def spConcreteChar (k : ℕ) : Fin 3 → CompactSp k → ℂ | ⟨0, _⟩ => groupChar (spTrivRep k) | ⟨1, _⟩ => groupChar (spFundGroupRep k) | ⟨2, _⟩ => groupChar (spAdjGroupRep k)
theorem sp_concrete_groupChar_orthonormal (k : ℕ) (hk : 1 ≤ k) (i j : Fin 3) :
    spWeylInner k (fun θ => spConcreteChar k i (spTorus k θ)) (fun θ => spConcreteChar k j (spTorus k θ)) = if i = j then 1 else 0 := by
  let wt : Fin 3 → Fin k → ℕ | ⟨0, _⟩ => spRhoWeight k | ⟨1, _⟩ => spFundWeight k | ⟨2, _⟩ => spAdjWeight k
  have hb (r : Fin 3) (θ : Fin k → ℝ) : spWeylDenom k θ * spConcreteChar k r (spTorus k θ) = spWeylAlt k (wt r) θ := by have h := sp_concrete_weylAlt_bridges k hk θ; fin_cases r; exact h.1; exact h.2.1; exact h.2.2
  have hr (θ : Fin k → ℝ) : spConcreteChar k i (spTorus k θ) * star (spConcreteChar k j (spTorus k θ)) * ((‖spWeylDenom k θ‖ ^ 2 : ℝ) : ℂ) = spWeylAlt k (wt i) θ * star (spWeylAlt k (wt j) θ) := by
    rw [show ((‖spWeylDenom k θ‖ ^ 2 : ℝ) : ℂ) = spWeylDenom k θ * star (spWeylDenom k θ) by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow], ← hb i θ, ← hb j θ, star_mul']; ring
  unfold spWeylInner; simp_rw [hr]
  rw [sp_weylAlt_orthogonality k (wt i) (wt j) (by fin_cases i; exact spRhoWeight_sa k; exact spFundWeight_sa k; exact spAdjWeight_sa k) (fun x => by fin_cases i; exact spRhoWeight_pos k x; exact spFundWeight_pos k x; exact spAdjWeight_pos k x) (by fin_cases j; exact spRhoWeight_sa k; exact spFundWeight_sa k; exact spAdjWeight_sa k) (fun x => by fin_cases j; exact spRhoWeight_pos k x; exact spFundWeight_pos k x; exact spAdjWeight_pos k x)]
  have hinj : wt i = wt j ↔ i = j := ⟨fun h => by have h0 := congrFun h ⟨0, hk⟩; fin_cases i <;> fin_cases j <;> simp [wt, spRhoWeight, spFundWeight, spAdjWeight] at h0 ⊢, fun h => by subst h; rfl⟩
  simp [hinj]

/-! ### 4. All-Rank `SO(2k + 1)` (`B_k`) and `SO(2k)` (`D_k`) Tori, Weyl Orthogonality, and Vector Bridges -/

/-- `2 × 2` rotation block, block direct sum, and maximal tori `T^k ⊂ SO(2k)` and `T^k ⊂ SO(2k + 1)`. -/
def rot2SO (t : ℝ) : CompactSO 2 :=
  ⟨⟨!![Real.cos t, -Real.sin t; Real.sin t, Real.cos t], by rw [Matrix.mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;> first | linear_combination Real.cos_sq_add_sin_sq t | ring⟩,
   by rw [Matrix.det_fin_two]; simp; linear_combination Real.cos_sq_add_sin_sq t⟩
def soBlockAppend {m n : ℕ} (A : CompactSO m) (B : CompactSO n) : CompactSO (m + n) :=
  ⟨⟨(Matrix.fromBlocks A.1.1 0 0 B.1.1).reindex finSumFinEquiv finSumFinEquiv, by
    have hA : A.1.1 * A.1.1ᵀ = 1 := by have h := A.1.2; rw [Matrix.mem_orthogonalGroup_iff] at h; exact h
    have hB : B.1.1 * B.1.1ᵀ = 1 := by have h := B.1.2; rw [Matrix.mem_orthogonalGroup_iff] at h; exact h
    have hblk : Matrix.fromBlocks A.1.1 0 0 B.1.1 * (Matrix.fromBlocks A.1.1 0 0 B.1.1)ᵀ = 1 := by rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]; simp [hA, hB, Matrix.fromBlocks_one]
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_reindex]; change Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks A.1.1 0 0 B.1.1) * Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks A.1.1 0 0 B.1.1)ᵀ = 1; rw [← map_mul, hblk, map_one]⟩,
   by rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, A.2, B.2, mul_one]⟩
private lemma soBlockAppend_trace {m n : ℕ} (A : CompactSO m) (B : CompactSO n) : (soBlockAppend A B).1.1.trace = A.1.1.trace + B.1.1.trace := by
  let M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.fromBlocks A.1.1 0 0 B.1.1
  change ∑ x : Fin (m + n), M (finSumFinEquiv.symm x) (finSumFinEquiv.symm x) = _; rw [Equiv.sum_comp finSumFinEquiv.symm (fun z => M z z)]; simp [M, Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
def soEvenTorus : (k : ℕ) → (Fin k → ℝ) → CompactSO (2 * k) | 0, _ => 1 | k + 1, θ => soBlockAppend (soEvenTorus k (Fin.init θ)) (rot2SO (θ (Fin.last k)))
def soOddTorus (k : ℕ) (θ : Fin k → ℝ) : CompactSO (2 * k + 1) := soBlockAppend (soEvenTorus k θ) (1 : CompactSO 1)
lemma soEvenTorus_trace : ∀ (k : ℕ) (θ : Fin k → ℝ), ((LinearMap.trace ℝ (Fin (2 * k) → ℝ) (soVecGroupRep (2 * k) (soEvenTorus k θ)) : ℝ) : ℂ) = ∑ i : Fin k, (eI 1 (θ i) + eI (-1) (θ i))
  | 0, _ => by simp [soEvenTorus]
  | k + 1, θ => by
      rw [char_soVecGroupRep, soEvenTorus, soBlockAppend_trace, Complex.ofReal_add]; have ih := soEvenTorus_trace k (Fin.init θ); rw [char_soVecGroupRep] at ih
      have hr : ((rot2SO (θ (Fin.last k))).1.1.trace : ℂ) = eI 1 (θ (Fin.last k)) + eI (-1) (θ (Fin.last k)) := by rw [eI_add_inv_eq_cos]; simp [rot2SO, Matrix.trace, Fin.sum_univ_two]; ring
      rw [ih, hr, Fin.sum_univ_castSucc]; rfl
lemma soOddTorus_trace (k : ℕ) (θ : Fin k → ℝ) : ((LinearMap.trace ℝ (Fin (2 * k + 1) → ℝ) (soVecGroupRep (2 * k + 1) (soOddTorus k θ)) : ℝ) : ℂ) = 1 + ∑ i : Fin k, (eI 1 (θ i) + eI (-1) (θ i)) := by
  rw [char_soVecGroupRep, soOddTorus, soBlockAppend_trace, Complex.ofReal_add]; have he := soEvenTorus_trace k θ; rw [char_soVecGroupRep] at he
  have h1 : ((1 : CompactSO 1).1.1.trace : ℂ) = 1 := by change (((1 : Matrix (Fin 1) (Fin 1) ℝ).trace : ℝ) : ℂ) = 1; simp
  rw [he, h1, add_comm]

/-- Type `B_k` (`SO(2k + 1)`) Weyl alternating sum, denominator, vector weight, orthogonality, and bridge. -/
def soOddWeylAlt (k : ℕ) (s : Fin k → ℕ) (θ : Fin k → ℝ) : ℂ := spAlt k (fun i => 2 * (s i : ℤ) + 1) (fun i => θ i / 2)
def soOddRhoWeight (k : ℕ) (i : Fin k) : ℕ := k - 1 - i.1
def soOddVecWeight (k : ℕ) (i : Fin k) : ℕ := if i.1 = 0 then k else k - 1 - i.1
def soOddWeylDenom (k : ℕ) (θ : Fin k → ℝ) : ℂ := soOddWeylAlt k (soOddRhoWeight k) θ
theorem soOdd_weylAlt_orthogonality (k : ℕ) (s₁ s₂ : Fin k → ℕ) (hs₁ : StrictAnti s₁) (hs₂ : StrictAnti s₂) :
    ((1 : ℂ) / ((2 ^ k * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k)) * torusInt k (fun θ => soOddWeylAlt k s₁ θ * star (soOddWeylAlt k s₂ θ)) = if s₁ = s₂ then 1 else 0 := by
  let u₁ : Fin k → ℤ := fun i => 2 * (s₁ i : ℤ) + 1; let u₂ : Fin k → ℤ := fun i => 2 * (s₂ i : ℤ) + 1
  have hdom (s : Fin k → ℕ) (hs : StrictAnti s) : (soOddCompactWeylData k).IsStrictDom (fun i => 2 * (s i : ℤ) + 1) := fun i => by
    change 0 < soOddSimpleCoroots k i ⬝ᵥ _; by_cases hlt : i.1 + 1 < k
    · rw [show soOddSimpleCoroots k i = spSimpleCoroots k i from funext fun j => by simp [soOddSimpleCoroots, hlt], spSimpleCoroots_dot, dif_pos hlt]; have := hs (show i < ⟨i.1 + 1, hlt⟩ from Nat.lt_succ_self i.1); omega
    · simp only [dotProduct, show ∀ j : Fin k, soOddSimpleCoroots k i j * (2 * (s j : ℤ) + 1) = if j = i then 2 * (2 * (s j : ℤ) + 1) else 0 from fun j => by simp [soOddSimpleCoroots, hlt, Fin.ext_iff], Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; omega
  have hodd (s : Fin k → ℕ) (θ : Fin k → ℝ) (i : Fin k) : weylAlt (soOddCompactWeylData k) (fun j => 2 * (s j : ℤ) + 1) (Function.update θ i (θ i + Real.pi)) = -weylAlt (soOddCompactWeylData k) (fun j => 2 * (s j : ℤ) + 1) θ := by
    unfold weylAlt; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun w _ => ?_
    let w' : WeylBC k := w; let m : Fin k → ℤ := w • (fun j => 2 * (s j : ℤ) + 1)
    have htc : torusChar k m (Function.update θ i (θ i + Real.pi)) = -torusChar k m θ := by
      unfold torusChar; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
      have her : ∏ j ∈ Finset.univ.erase i, Complex.exp ((m j : ℂ) * ((Function.update θ i (θ i + Real.pi) j : ℝ) : ℂ) * Complex.I) = ∏ j ∈ Finset.univ.erase i, Complex.exp ((m j : ℂ) * (θ j : ℂ) * Complex.I) := Finset.prod_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have hpi : eI (m i) (θ i + Real.pi) = -eI (m i) (θ i) := by
        rw [eI_add, eI_pi]; have hm1 : (-1 : ℂ) ^ (m i) = -1 := by
          change (-1 : ℂ) ^ (signedFreq k (weylBCEquiv k w') (fun l => 2 * (s l : ℤ) + 1) i) = -1; unfold signedFreq
          cases (weylBCEquiv k w').2 i <;> (simp only [↓reduceIte, Bool.false_eq_true, zpow_neg]; rw [show (2 * (s ((weylBCEquiv k w').1 i) : ℤ) + 1) = ((2 * s ((weylBCEquiv k w').1 i) + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, Odd.neg_one_pow ⟨_, rfl⟩]; try simp)
        rw [hm1]; ring
      rw [her]; change eI (m i) (θ i + Real.pi) * _ = -(eI (m i) (θ i) * _); rw [hpi]; ring
    change _ * torusChar k m _ = -(_ * torusChar k m _); rw [htc]; ring
  have heq (s : Fin k → ℕ) (θ : Fin k → ℝ) : soOddWeylAlt k s θ = weylAlt (soOddCompactWeylData k) (fun i => 2 * (s i : ℤ) + 1) (fun i => θ i / 2) := spAlt_eq_weylAlt k _ _
  have hcard : (Fintype.card (soOddCompactWeylData k).W : ℂ) = (2 ^ k * k.factorial : ℂ) := by change (Fintype.card (WeylBC k) : ℂ) = _; rw [Fintype.card_congr (weylBCEquiv k), card_signedPerm]; push_cast; rfl
  have hiff : u₁ = u₂ ↔ s₁ = s₂ := ⟨fun h => funext fun i => by have := congrFun h i; dsimp [u₁, u₂] at this; omega, fun h => by subst h; rfl⟩
  simp_rw [heq]; unfold torusInt
  rw [torusInt_comp_div_two k (f := fun φ => weylAlt (soOddCompactWeylData k) u₁ φ * star (weylAlt (soOddCompactWeylData k) u₂ φ)) ((continuous_weylAlt _ u₁).mul (continuous_star.comp (continuous_weylAlt _ u₂))) (fun θ i => by rw [hodd s₁, hodd s₂, star_neg]; ring),
    ← hcard, compact_weylAlt_orthogonality (soOddCompactWeylData k) (hdom s₁ hs₁) (hdom s₂ hs₂)]
  exact show (if u₁ = u₂ then (1 : ℂ) else 0) = if s₁ = s₂ then 1 else 0 by simp [hiff]
theorem soOdd_vec_weylAlt_bridge (k : ℕ) (hk : 1 ≤ k) (θ : Fin k → ℝ) :
    soOddWeylDenom k θ * ((LinearMap.trace ℝ (Fin (2 * k + 1) → ℝ) (soVecGroupRep (2 * k + 1) (soOddTorus k θ)) : ℝ) : ℂ) = soOddWeylAlt k (soOddVecWeight k) θ := by
  rw [soOddTorus_trace, mul_add, mul_one]
  have hcos : ∑ i : Fin k, (eI 1 (θ i) + eI (-1) (θ i)) = ∑ i : Fin k, (eI 2 (θ i / 2) + eI (-2) (θ i / 2)) := Finset.sum_congr rfl fun i _ => by rw [eI_half_even (dvd_refl 2), eI_half_even (dvd_neg.mpr (dvd_refl 2))]; rfl
  let u0 : Fin k → ℤ := fun i => 2 * (soOddRhoWeight k i : ℤ) + 1; let i0 : Fin k := ⟨0, hk⟩; let ilast : Fin k := ⟨k - 1, by omega⟩
  rw [hcos, soOddWeylDenom, soOddWeylAlt, spAlt_mul_cosSum k 2, Finset.sum_add_distrib]
  have hp (r : Fin k) : spAlt k (Function.update u0 r (u0 r + 2)) (fun i => θ i / 2) = if r = i0 then soOddWeylAlt k (soOddVecWeight k) θ else 0 := by
    by_cases hr : r = i0; { subst hr; rw [if_pos rfl, update_eq_ite0 hk]; unfold soOddWeylAlt; congr 1; funext j; split_ifs; { simp [u0, soOddVecWeight, soOddRhoWeight, i0, *]; omega }; { simp [u0, soOddVecWeight, soOddRhoWeight, *] } }
    · rw [if_neg hr]; have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h); exact spAlt_update_eq_zero (j := ⟨r.1 - 1, by omega⟩) (by simp [Fin.ext_iff]; omega) (by simp [u0, soOddRhoWeight]; omega) _
  have hm (r : Fin k) : spAlt k (Function.update u0 r (u0 r - 2)) (fun i => θ i / 2) = if r = ilast then -soOddWeylAlt k (soOddRhoWeight k) θ else 0 := by
    by_cases hr : r = ilast; { subst hr; rw [if_pos rfl, show Function.update u0 ilast (u0 ilast - 2) = Function.update u0 ilast (-u0 ilast) by congr 1; simp [u0, soOddRhoWeight, ilast], spAlt_neg_at]; rfl }
    · rw [if_neg hr]; have hlt : r.1 + 1 < k := by have : r.1 ≠ k - 1 := fun h => hr (Fin.ext h); omega
      exact spAlt_update_eq_zero (j := ⟨r.1 + 1, hlt⟩) (by simp [Fin.ext_iff]) (by simp [u0, soOddRhoWeight]; omega) _
  rw [Finset.sum_congr rfl fun r _ => hp r, Finset.sum_congr rfl fun r _ => hm r]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, soOddWeylAlt]; ring

/-- Type `D_k` (`SO(2k)`) Weyl alternating sum, two-determinant identity, orthogonality, and vector bridge. -/
def soEvenAlt (k : ℕ) (v : Fin k → ℤ) (θ : Fin k → ℝ) : ℂ := ∑ w : EvenSignedPerm k, (signedPermSign w.1 : ℂ) * ∏ i : Fin k, Complex.exp ((signedFreq k w.1 v i : ℂ) * (θ i : ℂ) * Complex.I)
def soEvenRhoWeight (k : ℕ) (i : Fin k) : ℤ := ((k - 1 - i.1 : ℕ) : ℤ)
def soEvenVecWeight (k : ℕ) (i : Fin k) : ℤ := if i.1 = 0 then (k : ℤ) else ((k - 1 - i.1 : ℕ) : ℤ)
def soEvenWeylDenom (k : ℕ) (θ : Fin k → ℝ) : ℂ := soEvenAlt k (soEvenRhoWeight k) θ
theorem two_mul_soEvenAlt_eq_det_add_det (k : ℕ) (v : Fin k → ℤ) (θ : Fin k → ℝ) :
    2 * soEvenAlt k v θ = Matrix.det (Matrix.of fun i j : Fin k => eI (v j) (θ i) + eI (-v j) (θ i)) + Matrix.det (Matrix.of fun i j : Fin k => eI (v j) (θ i) - eI (-v j) (θ i)) := by
  have hplus : Matrix.det (Matrix.of fun i j : Fin k => eI (v j) (θ i) + eI (-v j) (θ i)) = ∑ w : SignedPerm k, ((Equiv.Perm.sign w.1 : ℤ) : ℂ) * ∏ i : Fin k, eI (signedFreq k w v i) (θ i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun σ _ => ?_
    have hr (i : Fin k) : eI (v (σ i)) (θ i) + eI (-v (σ i)) (θ i) = ∑ b : Bool, eI (if b then -v (σ i) else v (σ i)) (θ i) := by rw [Fintype.sum_bool]; simp; ring
    simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul, hr, Fintype.prod_sum, Finset.mul_sum, signedFreq]
  rw [hplus, ← spAlt_eq_det, spAlt, ← Finset.sum_add_distrib]
  have ht (w : SignedPerm k) : ((Equiv.Perm.sign w.1 : ℤ) : ℂ) * (∏ i : Fin k, eI (signedFreq k w v i) (θ i)) + (signedPermSign w : ℂ) * (∏ i : Fin k, eI (signedFreq k w v i) (θ i)) =
      if Even (Finset.univ.filter (fun i : Fin k => w.2 i = true)).card then 2 * ((signedPermSign w : ℂ) * ∏ i : Fin k, eI (signedFreq k w v i) (θ i)) else 0 := by
    have hs : (signedPermSign w : ℂ) = ((Equiv.Perm.sign w.1 : ℤ) : ℂ) * (-1 : ℂ) ^ (Finset.univ.filter (fun i : Fin k => w.2 i = true)).card := by simp only [signedPermSign, Int.cast_mul, prod_ite_neg_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
    by_cases he : Even (Finset.univ.filter (fun i : Fin k => w.2 i = true)).card; { rw [if_pos he, hs, Even.neg_one_pow he]; ring }; { rw [if_neg he, hs, Odd.neg_one_pow (Nat.not_even_iff_odd.mp he)]; ring }
  simp_rw [ht]; rw [← Finset.sum_filter, ← Finset.mul_sum]; congr 1
  exact (Finset.sum_subtype (Finset.univ.filter (fun w : SignedPerm k => Even (Finset.univ.filter (fun i : Fin k => w.2 i = true)).card)) (fun _ => by simp) (fun w => (signedPermSign w : ℂ) * ∏ i : Fin k, eI (signedFreq k w v i) (θ i))).symm
private lemma soEvenAlt_update_eq_zero {k : ℕ} {v : Fin k → ℤ} {r j : Fin k} {c : ℤ} (hne : j ≠ r) (habs : v j = c ∨ v j = -c) (θ : Fin k → ℝ) : soEvenAlt k (Function.update v r c) θ = 0 := by
  have h2 := two_mul_soEvenAlt_eq_det_add_det k (Function.update v r c) θ; rcases habs with heq | hneg
  · rw [Matrix.det_zero_of_column_eq hne (fun i => by simp [Function.update_of_ne hne, heq]), Matrix.det_zero_of_column_eq hne (fun i => by simp [Function.update_of_ne hne, heq]), add_zero] at h2; exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · have hd1 : Matrix.det (Matrix.of fun i l : Fin k => eI (Function.update v r c l) (θ i) + eI (-Function.update v r c l) (θ i)) = 0 := Matrix.det_zero_of_column_eq hne fun i => by simp [Function.update_of_ne hne, hneg, add_comm]
    have hd2 : Matrix.det (Matrix.of fun i l : Fin k => eI (Function.update v r c l) (θ i) - eI (-Function.update v r c l) (θ i)) = 0 := by
      rw [← spAlt_eq_det]; have hz := spAlt_eq_zero_of_eq hne (m := Function.update (Function.update v r c) r (-Function.update v r c r)) (by simp [Function.update_of_ne hne, hneg]) θ; rw [spAlt_neg_at] at hz; exact neg_eq_zero.mp hz
    rw [hd1, hd2, add_zero] at h2; exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
theorem soEvenAlt_eq_weylAlt (k : ℕ) (hk : 1 ≤ k) (v : Fin k → ℤ) (θ : Fin k → ℝ) : soEvenAlt k v θ = weylAlt (soEvenCompactWeylData k hk) v θ := by
  unfold soEvenAlt weylAlt; refine Fintype.sum_equiv (weylDEquiv k).symm _ _ fun p => ?_; change (signedPermSign p.1 : ℂ) * _ = ((weylBCSign k ((weylDEquiv k).symm p).1 : ℤ) : ℂ) * torusChar k (signedFreq k (weylBCEquiv k ((weylDEquiv k).symm p).1) v) θ; rw [weylBCSign_eq, show weylBCEquiv k ((weylDEquiv k).symm p).1 = p.1 from congrArg Subtype.val ((weylDEquiv k).apply_symm_apply p)]; rfl
theorem soEven_weylAlt_orthogonality (k : ℕ) (hk : 1 ≤ k) (v₁ v₂ : Fin k → ℤ) (hv₁ : IsDominantD k v₁) (hv₂ : IsDominantD k v₂) :
    ((1 : ℂ) / ((2 ^ (k - 1) * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k)) * torusInt k (fun θ => soEvenAlt k v₁ θ * star (soEvenAlt k v₂ θ)) = if v₁ = v₂ then 1 else 0 := by
  have hcard : (Fintype.card (soEvenCompactWeylData k hk).W : ℂ) = (2 ^ (k - 1) * k.factorial : ℂ) := by change (Fintype.card (WeylD k) : ℂ) = _; rw [Fintype.card_congr (weylDEquiv k), card_evenSignedPerm k hk]; push_cast; rfl
  by_cases hk2 : 2 ≤ k; { simp_rw [soEvenAlt_eq_weylAlt k hk]; rw [← hcard]; exact compact_weylAlt_orthogonality (soEvenCompactWeylData k hk) ((soEvenStrictDom_iff hk2 v₁).mpr hv₁) ((soEvenStrictDom_iff hk2 v₂).mpr hv₂) }
  · have hk1 : k = 1 := by omega
    subst hk1; let c : Fin 1 → ℤ := fun _ => 1 + max (-v₁ 0) (-v₂ 0)
    have hdom (v : Fin 1 → ℤ) (hv : 0 < (v + c) 0) : (soEvenCompactWeylData 1 hk).IsStrictDom (v + c) := fun i => by have hi : i = 0 := Subsingleton.elim i 0; subst hi; simpa [soEvenCompactWeylData, soEvenSimpleCoroots, dotProduct] using hv
    have hw1 (v : Fin 1 → ℤ) (θ : Fin 1 → ℝ) : weylAlt (soEvenCompactWeylData 1 hk) v θ = torusChar 1 v θ := by unfold weylAlt; rw [Fintype.sum_eq_single (1 : (soEvenCompactWeylData 1 hk).W) (fun w hw => absurd (weylD_eq_one_of_one w) hw)]; simp
    have hshift (θ : Fin 1 → ℝ) : soEvenAlt 1 v₁ θ * star (soEvenAlt 1 v₂ θ) = weylAlt (soEvenCompactWeylData 1 hk) (v₁ + c) θ * star (weylAlt (soEvenCompactWeylData 1 hk) (v₂ + c) θ) := by rw [soEvenAlt_eq_weylAlt 1 hk, soEvenAlt_eq_weylAlt 1 hk, hw1, hw1, hw1, hw1, star_torusChar, star_torusChar, torusChar_add, torusChar_add]; congr 1; ext i; simp only [Pi.add_apply, Pi.neg_apply]; ring
    simp_rw [hshift]; rw [← hcard, compact_weylAlt_orthogonality (soEvenCompactWeylData 1 hk) (hdom v₁ (by dsimp [c]; omega)) (hdom v₂ (by dsimp [c]; omega))]; simp [add_left_inj c]
theorem soEven_vec_weylAlt_bridge (k : ℕ) (hk : 2 ≤ k) (θ : Fin k → ℝ) :
    soEvenWeylDenom k θ * ((LinearMap.trace ℝ (Fin (2 * k) → ℝ) (soVecGroupRep (2 * k) (soEvenTorus k θ)) : ℝ) : ℂ) = soEvenAlt k (soEvenVecWeight k) θ := by
  have hmul : soEvenWeylDenom k θ * (∑ i : Fin k, (eI 1 (θ i) + eI (-1) (θ i))) = ∑ r : Fin k, (soEvenAlt k (Function.update (soEvenRhoWeight k) r (soEvenRhoWeight k r + 1)) θ + soEvenAlt k (Function.update (soEvenRhoWeight k) r (soEvenRhoWeight k r - 1)) θ) :=
    signedSum_mul_cosSum Subtype.val (fun w : EvenSignedPerm k => signedPermSign w.1) 1 (soEvenRhoWeight k) θ
  rw [soEvenTorus_trace, hmul, Finset.sum_add_distrib]; let i0 : Fin k := ⟨0, by omega⟩
  have hp (r : Fin k) : soEvenAlt k (Function.update (soEvenRhoWeight k) r (soEvenRhoWeight k r + 1)) θ = if r = i0 then soEvenAlt k (soEvenVecWeight k) θ else 0 := by
    by_cases hr : r = i0; { subst hr; rw [if_pos rfl, update_eq_ite0 (by omega)]; congr 1; funext j; split_ifs; { simp [soEvenVecWeight, soEvenRhoWeight, i0, *]; omega }; { simp [soEvenVecWeight, soEvenRhoWeight, *] } }
    · rw [if_neg hr]; have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h); exact soEvenAlt_update_eq_zero (j := ⟨r.1 - 1, by omega⟩) (by simp [Fin.ext_iff]; omega) (Or.inl (by simp [soEvenRhoWeight]; omega)) θ
  have hm (r : Fin k) : soEvenAlt k (Function.update (soEvenRhoWeight k) r (soEvenRhoWeight k r - 1)) θ = 0 := by
    by_cases hlt : r.1 + 1 < k; { exact soEvenAlt_update_eq_zero (j := ⟨r.1 + 1, hlt⟩) (by simp [Fin.ext_iff]) (Or.inl (by simp [soEvenRhoWeight]; omega)) θ }
    · exact soEvenAlt_update_eq_zero (j := ⟨k - 2, by omega⟩) (by simp [Fin.ext_iff]; omega) (Or.inr (by simp [soEvenRhoWeight]; omega)) θ
  rw [Finset.sum_congr rfl fun r _ => hp r, Finset.sum_congr rfl fun r _ => hm r]; simp

/-! ### 5. Master Summary Theorem -/

/-- Master summary bundling all-rank `k`-D torus integration, Weyl groups `W(C_k) = W(B_k)` and
`W(D_k)`, exact all-rank Weyl-measure orthogonality for `Sp(k)`, `SO(2k + 1)`, and `SO(2k)`,
`Sp(k)` center parity and `2k`-Pieri rule, and concrete representation bridges & orthonormality. -/
theorem compact_classical_general_weyl_master :
    (∀ k (m : Fin k → ℤ), torusInt k (fun θ => ∏ i : Fin k, Complex.exp ((m i : ℂ) * (θ i : ℂ) * Complex.I)) = if m = 0 then (2 * Real.pi : ℂ) ^ k else 0) ∧
    (∀ k, Fintype.card (SignedPerm k) = 2 ^ k * k.factorial) ∧ (∀ k, 1 ≤ k → Fintype.card (EvenSignedPerm k) = 2 ^ (k - 1) * k.factorial) ∧
    (∀ k (s₁ s₂ : Fin k → ℕ), StrictAnti s₁ → (∀ i, 1 ≤ s₁ i) → StrictAnti s₂ → (∀ i, 1 ≤ s₂ i) → ((1 : ℂ) / ((2 ^ k * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k)) * torusInt k (fun θ => spWeylAlt k s₁ θ * star (spWeylAlt k s₂ θ)) = if s₁ = s₂ then 1 else 0) ∧
    (∀ k, 1 ≤ k → ∀ i j : Fin 3, spWeylInner k (fun θ => spConcreteChar k i (spTorus k θ)) (fun θ => spConcreteChar k j (spTorus k θ)) = if i = j then 1 else 0) ∧
    (∀ k (s₁ s₂ : Fin k → ℕ), StrictAnti s₁ → StrictAnti s₂ → ((1 : ℂ) / ((2 ^ k * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k)) * torusInt k (fun θ => soOddWeylAlt k s₁ θ * star (soOddWeylAlt k s₂ θ)) = if s₁ = s₂ then 1 else 0) ∧
    (∀ k, 1 ≤ k → ∀ θ, soOddWeylDenom k θ * ((LinearMap.trace ℝ (Fin (2 * k + 1) → ℝ) (soVecGroupRep (2 * k + 1) (soOddTorus k θ)) : ℝ) : ℂ) = soOddWeylAlt k (soOddVecWeight k) θ) ∧
    (∀ k, 1 ≤ k → ∀ (v₁ v₂ : Fin k → ℤ), IsDominantD k v₁ → IsDominantD k v₂ → ((1 : ℂ) / ((2 ^ (k - 1) * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k)) * torusInt k (fun θ => soEvenAlt k v₁ θ * star (soEvenAlt k v₂ θ)) = if v₁ = v₂ then 1 else 0) ∧
    (∀ k, 2 ≤ k → ∀ θ, soEvenWeylDenom k θ * ((LinearMap.trace ℝ (Fin (2 * k) → ℝ) (soVecGroupRep (2 * k) (soEvenTorus k θ)) : ℝ) : ℂ) = soEvenAlt k (soEvenVecWeight k) θ) :=
  ⟨torusInt_fourier, card_signedPerm, card_evenSignedPerm, fun k s₁ s₂ h1 p1 h2 p2 => sp_weylAlt_orthogonality k s₁ s₂ h1 p1 h2 p2,
   sp_concrete_groupChar_orthonormal, fun k s₁ s₂ h1 h2 => soOdd_weylAlt_orthogonality k s₁ s₂ h1 h2, soOdd_vec_weylAlt_bridge,
   fun k hk v₁ v₂ h1 h2 => soEven_weylAlt_orthogonality k hk v₁ v₂ h1 h2, soEven_vec_weylAlt_bridge⟩

end
end EverythingIsALie.CompactLie