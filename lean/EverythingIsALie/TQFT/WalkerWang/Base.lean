/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import EverythingIsALie.TQFT.ToricCode.ToricCode3DZNBase

/-!
# 3+1D Abelian Walker–Wang Base: Pre-Modular Categories, Free-Abelian Lifts, & 3D Homology

Establishes the algebraic and topological foundation for the 3+1D Abelian Walker–Wang lattice
model on an arbitrary periodic cubic 3-torus `T³(Lx, Ly, Lz)` (`2 ≤ Lx, Ly, Lz`):

1. **Finite Abelian Pre-Modular Category (`AbelianPreModular`):** Finite additive Abelian group
   `A` with unitary quadratic topological spin `θ : A → ℂ`, bilinear mutual braiding
   `B(a, b) = θ(a + b) θ(a)* θ(b)*`, transparent Müger center `mugerCenter 𝒜 : AddSubgroup A`,
   modularity predicate `IsModular 𝒜 := (mugerCenter 𝒜 = ⊥)`, character orthogonality, and the
   boson/fermion theorem for transparent particles (`a ∈ mugerCenter 𝒜 → θ(2 • a) = 1 ∧
   (θ a = 1 ∨ θ a = -1)`).
2. **Canonical Free-Abelian Lift (`FreeLift`):** Via the structure theorem for finite Abelian
   groups, constructs `π : (Fin r → ℤ) →+ A`, a section `lift : A → (Fin r → ℤ)`, and a unitary
   bicharacter `rhat : (Fin r → ℤ) → (Fin r → ℤ) → ℂ` satisfying `rhat x y * rhat y x = B(π x, π y)`,
   `rhat x x = θ(π x)`, and `rhat k₁ k₂ = 1` on `ker π × ker π`.
3. **3D Periodic Cubic Chain Complex over Arbitrary `AddCommGroup M`:** Vertex divergence `div`,
   plaquette boundary `bdry2`, 3-cube boundary `bdry3`, exact identities `div ∘ bdry2 = 0` and
   `bdry2 ∘ bdry3 = 0`, and the spanning-tree 3D homology decomposition `H₁(T³; M) ≃ M³`.
-/

namespace EverythingIsALie.TQFT.WalkerWang3D

open EverythingIsALie.TQFT.ToricCode3DZN

/-! ### 1. Finite Abelian Pre-Modular Category & Müger Center -/

/-- A finite Abelian pre-modular category `𝒜 = (A, θ)` specified by a finite additive Abelian
group `A` and a unitary quadratic topological spin `θ : A → ℂ`. -/
structure AbelianPreModular (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] where
  theta : A → ℂ
  theta_zero : theta 0 = 1
  norm_theta : ∀ a, ‖theta a‖ = 1
  theta_neg : ∀ a, theta (-a) = theta a
  braid_add_left : ∀ a a' b,
    theta (a + a' + b) * star (theta (a + a')) * star (theta b) =
      (theta (a + b) * star (theta a) * star (theta b)) *
        (theta (a' + b) * star (theta a') * star (theta b))

namespace AbelianPreModular
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] (𝒜 : AbelianPreModular A)

/-- Mutual braiding bicharacter `B(a, b) = θ(a + b) θ(a)* θ(b)*`. -/
def braid (a b : A) : ℂ := 𝒜.theta (a + b) * star (𝒜.theta a) * star (𝒜.theta b)

lemma theta_mul_star (a : A) : 𝒜.theta a * star (𝒜.theta a) = 1 := by
  simpa [Complex.star_def, Complex.normSq_eq_norm_sq, 𝒜.norm_theta a] using Complex.mul_conj (𝒜.theta a)
lemma star_mul_theta (a : A) : star (𝒜.theta a) * 𝒜.theta a = 1 := by rw [mul_comm, 𝒜.theta_mul_star]
lemma theta_ne_zero (a : A) : 𝒜.theta a ≠ 0 := fun h =>
  zero_ne_one (by have := 𝒜.theta_mul_star a; rwa [h, zero_mul] at this)
lemma theta_add (a b : A) : 𝒜.theta (a + b) = 𝒜.theta a * 𝒜.theta b * 𝒜.braid a b := by
  unfold braid
  calc 𝒜.theta (a + b)
      = 𝒜.theta (a + b) * (𝒜.theta a * star (𝒜.theta a)) * (𝒜.theta b * star (𝒜.theta b)) := by
        rw [𝒜.theta_mul_star, 𝒜.theta_mul_star, mul_one, mul_one]
    _ = 𝒜.theta a * 𝒜.theta b * (𝒜.theta (a + b) * star (𝒜.theta a) * star (𝒜.theta b)) := by ring
lemma braid_symm (a b : A) : 𝒜.braid a b = 𝒜.braid b a := by unfold braid; rw [add_comm a b]; ring
lemma braid_add_left' (a a' b : A) : 𝒜.braid (a + a') b = 𝒜.braid a b * 𝒜.braid a' b := 𝒜.braid_add_left a a' b
lemma braid_add_right (a b b' : A) : 𝒜.braid a (b + b') = 𝒜.braid a b * 𝒜.braid a b' := by
  rw [𝒜.braid_symm, 𝒜.braid_add_left', 𝒜.braid_symm b a, 𝒜.braid_symm b' a]
lemma braid_zero_left (b : A) : 𝒜.braid 0 b = 1 := by
  rw [braid, zero_add, 𝒜.theta_zero, star_one, mul_one, 𝒜.theta_mul_star]
lemma braid_zero_right (a : A) : 𝒜.braid a 0 = 1 := by rw [𝒜.braid_symm, 𝒜.braid_zero_left]
lemma norm_braid (a b : A) : ‖𝒜.braid a b‖ = 1 := by unfold braid; simp [𝒜.norm_theta]
lemma braid_mul_star (a b : A) : 𝒜.braid a b * star (𝒜.braid a b) = 1 := by
  simpa [Complex.star_def, Complex.normSq_eq_norm_sq, 𝒜.norm_braid a b] using Complex.mul_conj (𝒜.braid a b)
lemma star_mul_braid (a b : A) : star (𝒜.braid a b) * 𝒜.braid a b = 1 := by rw [mul_comm, 𝒜.braid_mul_star]
lemma braid_ne_zero (a b : A) : 𝒜.braid a b ≠ 0 := fun h =>
  zero_ne_one (by have := 𝒜.braid_mul_star a b; rwa [h, zero_mul] at this)
lemma braid_neg_left (a b : A) : 𝒜.braid (-a) b = star (𝒜.braid a b) :=
  mul_left_cancel₀ (𝒜.braid_ne_zero a b) <| by rw [← 𝒜.braid_add_left', add_neg_cancel, 𝒜.braid_zero_left, 𝒜.braid_mul_star]
lemma braid_neg_right (a b : A) : 𝒜.braid a (-b) = star (𝒜.braid a b) := by rw [𝒜.braid_symm, 𝒜.braid_neg_left, 𝒜.braid_symm]
lemma braid_sub_left (a a' b : A) : 𝒜.braid (a - a') b = 𝒜.braid a b * star (𝒜.braid a' b) := by
  rw [sub_eq_add_neg, 𝒜.braid_add_left', 𝒜.braid_neg_left]
lemma braid_sub_right (a b b' : A) : 𝒜.braid a (b - b') = 𝒜.braid a b * star (𝒜.braid a b') := by
  rw [sub_eq_add_neg, 𝒜.braid_add_right, 𝒜.braid_neg_right]
lemma braid_sum_left {ι : Type*} (S : Finset ι) (f : ι → A) (b : A) :
    𝒜.braid (∑ i ∈ S, f i) b = ∏ i ∈ S, 𝒜.braid (f i) b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [𝒜.braid_zero_left]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, 𝒜.braid_add_left', ih]
lemma braid_sum_right {ι : Type*} (S : Finset ι) (a : A) (f : ι → A) :
    𝒜.braid a (∑ i ∈ S, f i) = ∏ i ∈ S, 𝒜.braid a (f i) := by
  rw [𝒜.braid_symm, 𝒜.braid_sum_left]; exact Finset.prod_congr rfl fun i _ => 𝒜.braid_symm (f i) a
lemma braid_self (a : A) : 𝒜.braid a a = 𝒜.theta a ^ 2 := by
  have h1 : (1 : ℂ) = 𝒜.theta a ^ 2 * star (𝒜.braid a a) := by
    calc (1 : ℂ) = 𝒜.theta (a + -a) := by rw [add_neg_cancel, 𝒜.theta_zero]
      _ = 𝒜.theta a * 𝒜.theta (-a) * 𝒜.braid a (-a) := 𝒜.theta_add a (-a)
      _ = 𝒜.theta a ^ 2 * star (𝒜.braid a a) := by rw [𝒜.theta_neg, 𝒜.braid_neg_right]; ring
  calc 𝒜.braid a a = (𝒜.theta a ^ 2 * star (𝒜.braid a a)) * 𝒜.braid a a := by rw [← h1, one_mul]
    _ = 𝒜.theta a ^ 2 * (star (𝒜.braid a a) * 𝒜.braid a a) := by ring
    _ = 𝒜.theta a ^ 2 := by rw [𝒜.star_mul_braid, mul_one]
lemma braid_nsmul_left (n : ℕ) (a b : A) : 𝒜.braid (n • a) b = 𝒜.braid a b ^ n := by
  induction n with | zero => simp [𝒜.braid_zero_left] | succ n ih => rw [succ_nsmul, 𝒜.braid_add_left', ih, pow_succ]
lemma braid_nsmul_right (n : ℕ) (a b : A) : 𝒜.braid a (n • b) = 𝒜.braid a b ^ n := by
  rw [𝒜.braid_symm, 𝒜.braid_nsmul_left, 𝒜.braid_symm]
lemma braid_zsmul_left (k : ℤ) (a b : A) : 𝒜.braid (k • a) b = 𝒜.braid a b ^ k := by
  cases k with
  | ofNat n => simpa using 𝒜.braid_nsmul_left n a b
  | negSucc n =>
    rw [negSucc_zsmul, 𝒜.braid_neg_left, 𝒜.braid_nsmul_left, zpow_negSucc, star_pow, ← inv_pow]
    congr 1; exact eq_inv_of_mul_eq_one_right (𝒜.braid_mul_star a b)
lemma braid_zsmul_right (k : ℤ) (a b : A) : 𝒜.braid a (k • b) = 𝒜.braid a b ^ k := by
  rw [𝒜.braid_symm, 𝒜.braid_zsmul_left, 𝒜.braid_symm]
lemma theta_nsmul (n : ℕ) (a : A) : 𝒜.theta (n • a) = 𝒜.theta a ^ (n ^ 2) := by
  induction n with
  | zero => simp [𝒜.theta_zero]
  | succ n ih => rw [succ_nsmul, 𝒜.theta_add, ih, 𝒜.braid_nsmul_left, 𝒜.braid_self, ← pow_mul, ← pow_succ, ← pow_add]; congr 1; ring
lemma theta_zsmul (k : ℤ) (a : A) : 𝒜.theta (k • a) = 𝒜.theta a ^ (k * k) := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, show (n : ℤ) * (n : ℤ) = ((n ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    exact 𝒜.theta_nsmul n a
  | negSucc n =>
    rw [negSucc_zsmul, 𝒜.theta_neg, 𝒜.theta_nsmul,
      show (Int.negSucc n) * (Int.negSucc n) = (((n + 1) ^ 2 : ℕ) : ℤ) by simp [Int.negSucc_eq]; ring, zpow_natCast]

/-- The Müger (transparent) center `Z₂(𝒜) = { a ∈ A | ∀ b, B(a, b) = 1 }`. -/
def mugerCenter : AddSubgroup A where
  carrier := { a | ∀ b : A, 𝒜.braid a b = 1 }
  zero_mem' := fun b => 𝒜.braid_zero_left b
  add_mem' := fun ha hb c => by rw [𝒜.braid_add_left', ha c, hb c, one_mul]
  neg_mem' := fun ha c => by rw [𝒜.braid_neg_left, ha c, star_one]

lemma mem_mugerCenter_iff (a : A) : a ∈ 𝒜.mugerCenter ↔ ∀ b : A, 𝒜.braid a b = 1 := Iff.rfl
/-- Modularity predicate: the Müger center is trivial (`Z₂(𝒜) = {0}`). -/
def IsModular : Prop := 𝒜.mugerCenter = ⊥

lemma isModular_iff : 𝒜.IsModular ↔ ∀ a : A, (∀ b : A, 𝒜.braid a b = 1) → a = 0 := by
  constructor
  · intro h a ha; exact AddSubgroup.mem_bot.mp (h ▸ ha)
  · intro h; ext a; simp only [mem_mugerCenter_iff, AddSubgroup.mem_bot]
    exact ⟨h a, fun ha b => by subst ha; exact 𝒜.braid_zero_left b⟩

/-- **Transparent Particles are Bosons or Fermions:** every `a ∈ mugerCenter 𝒜` satisfies
`θ(2 • a) = 1` and `θ(a) ∈ {1, -1}`. -/
theorem mugerCenter_spin_boson_or_fermion {a : A} (ha : a ∈ 𝒜.mugerCenter) :
    𝒜.theta (2 • a) = 1 ∧ (𝒜.theta a = 1 ∨ 𝒜.theta a = -1) := by
  have hsq : 𝒜.theta a ^ 2 = 1 := by rw [← 𝒜.braid_self, ha a]
  exact ⟨by rw [two_nsmul, 𝒜.theta_add, ha a, mul_one, ← sq, hsq], sq_eq_one_iff.mp hsq⟩

/-- Character orthogonality for the braiding bicharacter `B`. -/
theorem sum_braid_eq (b : A) :
    open Classical in
    ∑ a : A, 𝒜.braid a b = if b ∈ 𝒜.mugerCenter then (Fintype.card A : ℂ) else 0 := by
  classical
  by_cases hb : b ∈ 𝒜.mugerCenter
  · rw [if_pos hb]
    have h1 : ∀ a : A, 𝒜.braid a b = 1 := fun a => by rw [𝒜.braid_symm]; exact hb a
    simp [h1]
  · rw [if_neg hb]
    have hex : ∃ a₀ : A, 𝒜.braid a₀ b ≠ 1 := by
      by_contra hall; push Not at hall; exact hb fun a => by rw [𝒜.braid_symm]; exact hall a
    rcases hex with ⟨a₀, ha₀⟩
    have hshift : (∑ a : A, 𝒜.braid a b) = 𝒜.braid a₀ b * ∑ a : A, 𝒜.braid a b := by
      calc (∑ a : A, 𝒜.braid a b)
          = ∑ a : A, 𝒜.braid (a₀ + a) b := (Fintype.sum_equiv (Equiv.addLeft a₀) _ _ fun _ => rfl).symm
        _ = ∑ a : A, (𝒜.braid a₀ b * 𝒜.braid a b) := Finset.sum_congr rfl fun a _ => 𝒜.braid_add_left' a₀ a b
        _ = 𝒜.braid a₀ b * ∑ a : A, 𝒜.braid a b := (Finset.mul_sum _ _ _).symm
    exact (mul_eq_zero.mp (by linear_combination -hshift : (𝒜.braid a₀ b - 1) * _ = 0)).resolve_left
      (sub_ne_zero.mpr ha₀)

end AbelianPreModular

/-! ### 2. Canonical Free-Abelian Lift & Half-Braiding Bicharacter -/

/-- Free-Abelian resolution `π : (Fin rank → ℤ) →+ A` equipped with a section `lift` and a
unitary half-braiding bicharacter `rhat` vanishing on `ker π × ker π`. -/
structure FreeLift {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (𝒜 : AbelianPreModular A) where
  rank : ℕ
  pi : (Fin rank → ℤ) →+ A
  lift : A → (Fin rank → ℤ)
  rhat : (Fin rank → ℤ) → (Fin rank → ℤ) → ℂ
  pi_lift : ∀ a, pi (lift a) = a
  lift_zero : lift 0 = 0
  norm_rhat : ∀ x y, ‖rhat x y‖ = 1
  rhat_add_left : ∀ x₁ x₂ y, rhat (x₁ + x₂) y = rhat x₁ y * rhat x₂ y
  rhat_add_right : ∀ x y₁ y₂, rhat x (y₁ + y₂) = rhat x y₁ * rhat x y₂
  rhat_symm_mul : ∀ x y, rhat x y * rhat y x = 𝒜.braid (pi x) (pi y)
  rhat_diag : ∀ x, rhat x x = 𝒜.theta (pi x)
  rhat_ker_ker : ∀ k₁ k₂, pi k₁ = 0 → pi k₂ = 0 → rhat k₁ k₂ = 1

namespace FreeLift
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {𝒜 : AbelianPreModular A}
  (L : FreeLift 𝒜)

lemma rhat_mul_star (x y : Fin L.rank → ℤ) : L.rhat x y * star (L.rhat x y) = 1 := by
  simpa [Complex.star_def, Complex.normSq_eq_norm_sq, L.norm_rhat x y] using Complex.mul_conj (L.rhat x y)
lemma star_mul_rhat (x y : Fin L.rank → ℤ) : star (L.rhat x y) * L.rhat x y = 1 := by rw [mul_comm, L.rhat_mul_star]
lemma rhat_ne_zero (x y : Fin L.rank → ℤ) : L.rhat x y ≠ 0 := fun h =>
  zero_ne_one (by have := L.rhat_mul_star x y; rwa [h, zero_mul] at this)
lemma rhat_zero_left (y : Fin L.rank → ℤ) : L.rhat 0 y = 1 :=
  mul_left_cancel₀ (L.rhat_ne_zero 0 y) (by simpa using (L.rhat_add_left 0 0 y).symm)
lemma rhat_zero_right (x : Fin L.rank → ℤ) : L.rhat x 0 = 1 :=
  mul_left_cancel₀ (L.rhat_ne_zero x 0) (by simpa using (L.rhat_add_right x 0 0).symm)
lemma rhat_neg_left (x y : Fin L.rank → ℤ) : L.rhat (-x) y = star (L.rhat x y) :=
  mul_left_cancel₀ (L.rhat_ne_zero x y) <| by rw [← L.rhat_add_left, add_neg_cancel, L.rhat_zero_left, L.rhat_mul_star]
lemma rhat_neg_right (x y : Fin L.rank → ℤ) : L.rhat x (-y) = star (L.rhat x y) :=
  mul_left_cancel₀ (L.rhat_ne_zero x y) <| by rw [← L.rhat_add_right, add_neg_cancel, L.rhat_zero_right, L.rhat_mul_star]
lemma rhat_sub_left (x₁ x₂ y : Fin L.rank → ℤ) : L.rhat (x₁ - x₂) y = L.rhat x₁ y * star (L.rhat x₂ y) := by
  rw [sub_eq_add_neg, L.rhat_add_left, L.rhat_neg_left]
lemma rhat_sub_right (x y₁ y₂ : Fin L.rank → ℤ) : L.rhat x (y₁ - y₂) = L.rhat x y₁ * star (L.rhat x y₂) := by
  rw [sub_eq_add_neg, L.rhat_add_right, L.rhat_neg_right]
lemma rhat_ker_flip {k x : Fin L.rank → ℤ} (hk : L.pi k = 0) : L.rhat x k = star (L.rhat k x) :=
  mul_left_cancel₀ (L.rhat_ne_zero k x) <| by rw [L.rhat_symm_mul, hk, 𝒜.braid_zero_left, L.rhat_mul_star]
lemma rhat_flip_ker {k x : Fin L.rank → ℤ} (hk : L.pi k = 0) : star (L.rhat x k) = L.rhat k x := by
  rw [L.rhat_ker_flip hk, star_star]
end FreeLift

/-- Every finite Abelian pre-modular category admits a canonical `FreeLift` via the structure
theorem for finite Abelian groups. -/
noncomputable def canonicalFreeLift {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (𝒜 : AbelianPreModular A) : FreeLift 𝒜 := by
  classical
  have hstr := AddCommGroup.equiv_directSum_zmod_of_finite' A
  let ι : Type := Classical.choose hstr; let h1 := Classical.choose_spec hstr
  let instF : Fintype ι := Classical.choose h1; let h2 := Classical.choose_spec h1
  let n : ι → ℕ := Classical.choose h2; let h3 := Classical.choose_spec h2
  let e0 : A ≃+ DirectSum ι (fun i => ZMod (n i)) := Classical.choice h3.2
  let r : ℕ := @Fintype.card ι instF; let eFin : ι ≃ Fin r := @Fintype.equivFin ι instF
  let m : Fin r → ℕ := fun i => n (eFin.symm i)
  haveI : ∀ i : Fin r, NeZero (m i) := fun i => ⟨by have hlt : 1 < m i := h3.1 (eFin.symm i); omega⟩
  let ePi : DirectSum ι (fun j => ZMod (n j)) ≃+ (∀ i : Fin r, ZMod (m i)) :=
    { toFun := fun d i => d (eFin.symm i)
      invFun := fun f => ∑ i : Fin r, DirectSum.of (fun j => ZMod (n j)) (eFin.symm i) (f i)
      left_inv := fun d => by
        ext j; obtain ⟨k, rfl⟩ := eFin.symm.surjective j; simp only [DirectSum.sum_apply]
        rw [Finset.sum_eq_single k (fun i _ hi => DirectSum.of_eq_of_ne (eFin.symm i) (eFin.symm k) _
          fun h => hi (eFin.symm.injective h.symm)) (by simp)]
        exact DirectSum.of_eq_same (β := fun j => ZMod (n j)) (eFin.symm k) (d (eFin.symm k))
      right_inv := fun f => by
        funext i; simp only [DirectSum.sum_apply]
        rw [Finset.sum_eq_single i (fun k _ hk => DirectSum.of_eq_of_ne (eFin.symm k) (eFin.symm i) _
          fun h => hk (eFin.symm.injective h.symm)) (by simp)]
        exact DirectSum.of_eq_same (β := fun j => ZMod (n j)) (eFin.symm i) (f i)
      map_add' := fun _ _ => by funext i; simp }
  let e : A ≃+ (∀ i : Fin r, ZMod (m i)) := e0.trans ePi
  let pi : (Fin r → ℤ) →+ A :=
    { toFun := fun x => e.symm (fun i => (x i : ZMod (m i)))
      map_zero' := by
        rw [show (fun i : Fin r => (((0 : Fin r → ℤ) i : ℤ) : ZMod (m i))) = 0 from
          funext fun _ => by simp, map_zero]
      map_add' := fun x y => by rw [← map_add]; congr 1; funext i; simp }
  let lift : A → (Fin r → ℤ) := fun a i => ((e a i).val : ℤ)
  let gen : Fin r → A := fun i => e.symm (Pi.single i 1)
  have hpi_sum : ∀ x : Fin r → ℤ, pi x = ∑ i : Fin r, x i • gen i := fun x => by
    apply e.injective
    simp only [pi, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.apply_symm_apply, map_sum, map_zsmul, gen]
    funext i; simp only [Finset.sum_apply, zsmul_eq_mul]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne (Ne.symm hj)]) (by simp)]; simp
  have hgen_ord : ∀ i : Fin r, m i • gen i = 0 := fun i => by
    apply e.injective; simp only [gen, map_nsmul, AddEquiv.apply_symm_apply, map_zero]
    funext j; by_cases hji : j = i
    · subst hji; simp [nsmul_eq_mul]
    · simp [Pi.single_eq_of_ne hji]
  let rMat : Fin r → Fin r → ℂ := fun i j =>
    if i = j then 𝒜.theta (gen i) else if i < j then 𝒜.braid (gen i) (gen j) else 1
  have hrMat_norm : ∀ i j, ‖rMat i j‖ = 1 := fun i j => by
    simp only [rMat]; split_ifs <;> simp [𝒜.norm_theta, 𝒜.norm_braid]
  have hrMat_ne : ∀ i j, rMat i j ≠ 0 := fun i j h =>
    zero_ne_one (by have := hrMat_norm i j; rwa [h, norm_zero] at this)
  have hrMat_symm : ∀ i j, rMat i j * rMat j i = 𝒜.braid (gen i) (gen j) := fun i j => by
    simp only [rMat]; rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [if_neg (ne_of_lt hlt), if_pos hlt, if_neg (ne_of_lt hlt).symm, if_neg (not_lt.mpr (le_of_lt hlt)), mul_one]
    · rw [if_pos rfl, ← sq, 𝒜.braid_self]
    · rw [if_neg (ne_of_gt hgt), if_neg (not_lt.mpr (le_of_lt hgt)), if_neg (ne_of_gt hgt).symm, if_pos hgt, one_mul, 𝒜.braid_symm]
  let rhat : (Fin r → ℤ) → (Fin r → ℤ) → ℂ := fun x y => ∏ i : Fin r, ∏ j : Fin r, rMat i j ^ (x i * y j)
  have hrhat_add_l : ∀ x₁ x₂ y, rhat (x₁ + x₂) y = rhat x₁ y * rhat x₂ y := fun x₁ x₂ y => by
    simp only [rhat, Pi.add_apply, add_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => zpow_add₀ (hrMat_ne i j) _ _
  have hrhat_add_r : ∀ x y₁ y₂, rhat x (y₁ + y₂) = rhat x y₁ * rhat x y₂ := fun x y₁ y₂ => by
    simp only [rhat, Pi.add_apply, mul_add, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => zpow_add₀ (hrMat_ne i j) _ _
  have hrhat_symm : ∀ x y, rhat x y * rhat y x = 𝒜.braid (pi x) (pi y) := fun x y => by
    rw [hpi_sum x, hpi_sum y, 𝒜.braid_sum_left]
    simp_rw [𝒜.braid_sum_right, 𝒜.braid_zsmul_left, 𝒜.braid_zsmul_right, ← zpow_mul]; simp only [rhat]
    have hswap : (∏ i : Fin r, ∏ j : Fin r, rMat i j ^ (y i * x j)) = ∏ i : Fin r, ∏ j : Fin r, rMat j i ^ (x i * y j) := by
      rw [Finset.prod_comm]; exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by rw [mul_comm]
    rw [hswap, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => by rw [← mul_zpow, hrMat_symm i j, mul_comm (x i) (y j)]
  have hrhat_diag : ∀ x, rhat x x = 𝒜.theta (pi x) := fun x => by
    have hSingle : ∀ (k : Fin r) (z : ℤ), rhat (Pi.single k z) (Pi.single k z) = 𝒜.theta (pi (Pi.single k z)) := fun k z => by
      have hpi_s : pi (Pi.single k z) = z • gen k := by
        rw [hpi_sum, Finset.sum_eq_single k (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp
      rw [hpi_s, 𝒜.theta_zsmul]; simp only [rhat]
      rw [Finset.prod_eq_single k (fun i _ hi => Finset.prod_eq_one fun j _ => by simp [Pi.single_eq_of_ne hi]) (by simp),
        Finset.prod_eq_single k (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp [rMat]
    have hInd : ∀ S : Finset (Fin r),
        rhat (∑ i ∈ S, Pi.single i (x i)) (∑ i ∈ S, Pi.single i (x i)) = 𝒜.theta (pi (∑ i ∈ S, Pi.single i (x i))) := fun S => by
      induction S using Finset.induction_on with
      | empty => simp [rhat, 𝒜.theta_zero]
      | insert k S hk ih =>
        rw [Finset.sum_insert hk, hrhat_add_l, hrhat_add_r, hrhat_add_r, map_add, 𝒜.theta_add, ← hrhat_symm, hSingle, ih]; ring
    rw [show x = ∑ i : Fin r, Pi.single i (x i) by
      funext k; rw [Finset.sum_apply, Finset.sum_eq_single k (fun j _ hj => Pi.single_eq_of_ne (Ne.symm hj) _) (by simp)]; simp]
    exact hInd Finset.univ
  exact
    { rank := r, pi := pi, lift := lift, rhat := rhat
      pi_lift := fun a => by
        simp only [pi, lift, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [show (fun i : Fin r => (((e a i).val : ℤ) : ZMod (m i))) = e a from funext fun i => by simp,
          AddEquiv.symm_apply_apply]
      lift_zero := by funext i; simp [lift]
      norm_rhat := fun x y => by simp only [rhat, norm_prod, norm_zpow, hrMat_norm, one_zpow, Finset.prod_const_one]
      rhat_add_left := hrhat_add_l, rhat_add_right := hrhat_add_r
      rhat_symm_mul := hrhat_symm, rhat_diag := hrhat_diag
      rhat_ker_ker := fun k₁ k₂ hk₁ hk₂ => by
        have hdvd : ∀ (k : Fin r → ℤ), pi k = 0 → ∀ i : Fin r, (m i : ℤ) ∣ k i := fun k hk i => by
          have h0 := congrFun (congrArg e hk) i
          simp only [pi, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.apply_symm_apply, map_zero, Pi.zero_apply] at h0
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (k i) (m i)).mp h0
        simp only [rhat]
        refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
        rcases hdvd k₁ hk₁ i with ⟨a, ha⟩; rcases hdvd k₂ hk₂ j with ⟨b, hb⟩
        simp only [rMat]; split_ifs with hij hlt
        · subst hij
          rw [ha, hb, show (m i : ℤ) * a * ((m i : ℤ) * b) = (((m i) ^ 2 : ℕ) : ℤ) * (a * b) by push_cast; ring,
            zpow_mul, zpow_natCast, ← 𝒜.theta_nsmul, hgen_ord i, 𝒜.theta_zero, one_zpow]
        · rw [ha, show (m i : ℤ) * a * k₂ j = ((m i : ℕ) : ℤ) * (a * k₂ j) by ring, zpow_mul,
            zpow_natCast, ← 𝒜.braid_nsmul_left, hgen_ord i, 𝒜.braid_zero_left, one_zpow]
        · exact one_zpow _ }

/-! ### 3. 3D Periodic Cubic Chain Complex & Spanning-Tree Homology over Arbitrary `AddCommGroup M` -/

lemma stepBack_comm {Lx Ly Lz : ℕ} (μ ν : Fin 3) (v : V Lx Ly Lz) :
    stepBack μ (stepBack ν v) = stepBack ν (stepBack μ v) := by
  rcases v with ⟨x, y, z⟩; fin_cases μ <;> fin_cases ν <;> simp [stepBack]
lemma step_stepBack {Lx Ly Lz : ℕ} (μ : Fin 3) (v : V Lx Ly Lz) : step μ (stepBack μ v) = v := by
  rcases v with ⟨x, y, z⟩; fin_cases μ <;> simp [step, stepBack]
lemma stepBack_step {Lx Ly Lz : ℕ} (μ : Fin 3) (v : V Lx Ly Lz) : stepBack μ (step μ v) = v := by
  rcases v with ⟨x, y, z⟩; fin_cases μ <;> simp [step, stepBack]

/-- Vertex divergence `div c v = ∑_μ (c(v, μ) - c(v - e_μ, μ))` (outgoing minus incoming). -/
def div {M : Type*} [AddCommGroup M] {Lx Ly Lz : ℕ} (c : E Lx Ly Lz → M) : V Lx Ly Lz → M :=
  fun v => ∑ μ : Fin 3, (c (v, μ) - c (stepBack μ v, μ))

/-- Oriented boundary `∂₂ f : E → M` of a 2-chain `f : P → M` on `T³(Lx, Ly, Lz)`. -/
def bdry2 {M : Type*} [AddCommGroup M] {Lx Ly Lz : ℕ} (f : P Lx Ly Lz → M) : E Lx Ly Lz → M
  | (u, μ) => let (d₁, d₂) := plaqDirs μ; f (u, d₂) - f (stepBack d₁ u, d₂) + f (stepBack d₂ u, d₁) - f (u, d₁)

/-- Oriented 3-cube boundary `∂₃ q : P → M` of a 3-chain `q : V → M`. -/
def bdry3 {M : Type*} [AddCommGroup M] {Lx Ly Lz : ℕ} (q : V Lx Ly Lz → M) : P Lx Ly Lz → M
  | (v, d) => q v - q (stepBack d v)

section ChainComplex
variable {M : Type*} [AddCommGroup M] {Lx Ly Lz : ℕ}

lemma div_zero : div (0 : E Lx Ly Lz → M) = 0 := by funext v; simp [div]
lemma div_add (c₁ c₂ : E Lx Ly Lz → M) : div (c₁ + c₂) = div c₁ + div c₂ := by
  funext v; simp only [div, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by abel
lemma div_sub (c₁ c₂ : E Lx Ly Lz → M) : div (c₁ - c₂) = div c₁ - div c₂ := by
  funext v; simp only [div, Pi.sub_apply, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by abel
lemma div_neg (c : E Lx Ly Lz → M) : div (-c) = -div c := by
  funext v; simp only [div, Pi.neg_apply, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by abel
lemma bdry2_zero : bdry2 (0 : P Lx Ly Lz → M) = 0 := by funext ⟨u, μ⟩; simp [bdry2]
lemma bdry2_add (f g : P Lx Ly Lz → M) : bdry2 (f + g) = bdry2 f + bdry2 g := by
  funext ⟨u, μ⟩; simp only [bdry2, Pi.add_apply]; abel
lemma bdry2_sub (f g : P Lx Ly Lz → M) : bdry2 (f - g) = bdry2 f - bdry2 g := by
  funext ⟨u, μ⟩; simp only [bdry2, Pi.sub_apply]; abel
lemma bdry2_neg (f : P Lx Ly Lz → M) : bdry2 (-f) = -bdry2 f := by
  funext ⟨u, μ⟩; simp only [bdry2, Pi.neg_apply]; abel
lemma bdry3_zero : bdry3 (0 : V Lx Ly Lz → M) = 0 := by funext ⟨v, d⟩; simp [bdry3]
lemma bdry3_add (q₁ q₂ : V Lx Ly Lz → M) : bdry3 (q₁ + q₂) = bdry3 q₁ + bdry3 q₂ := by
  funext ⟨v, d⟩; simp only [bdry3, Pi.add_apply]; abel
lemma bdry3_neg (q : V Lx Ly Lz → M) : bdry3 (-q) = -bdry3 q := by
  funext ⟨v, d⟩; simp only [bdry3, Pi.neg_apply]; abel
/-- **Exact Chain Complex Identities (`div ∘ ∂₂ = 0` and `∂₂ ∘ ∂₃ = 0`).** -/
theorem div_bdry2 (f : P Lx Ly Lz → M) : div (bdry2 f) = 0 := by
  funext ⟨x, y, z⟩; simp only [div, Fin.sum_univ_three, bdry2, plaqDirs, stepBack, Pi.zero_apply]; abel
theorem bdry2_bdry3 (q : V Lx Ly Lz → M) : bdry2 (bdry3 q) = 0 := by
  funext ⟨u, μ⟩; simp only [bdry2, bdry3, Pi.zero_apply]; rw [stepBack_comm (plaqDirs μ).1 (plaqDirs μ).2 u]; abel
lemma div_map {M' : Type*} [AddCommGroup M'] (φ : M →+ M') (c : E Lx Ly Lz → M) (v : V Lx Ly Lz) :
    div (fun e => φ (c e)) v = φ (div c v) := by simp [div, map_sum, map_sub]
lemma bdry2_map {M' : Type*} [AddCommGroup M'] (φ : M →+ M') (f : P Lx Ly Lz → M) (e : E Lx Ly Lz) :
    bdry2 (fun p => φ (f p)) e = φ (bdry2 f e) := by rcases e with ⟨u, μ⟩; simp [bdry2, map_add, map_sub]
lemma bdry3_map {M' : Type*} [AddCommGroup M'] (φ : M →+ M') (q : V Lx Ly Lz → M) (p : P Lx Ly Lz) :
    bdry3 (fun v => φ (q v)) p = φ (bdry3 q p) := by rcases p with ⟨v, d⟩; simp [bdry3, map_sub]

/-- Total 1-cycle flux piercing the three coordinate 2-tori of `T³(Lx, Ly, Lz)`. -/
def fluxX [NeZero Ly] [NeZero Lz] (c : E Lx Ly Lz → M) : M := ∑ y : ZMod Ly, ∑ z : ZMod Lz, c ((0, y, z), 0)
def fluxY [NeZero Lx] [NeZero Lz] (c : E Lx Ly Lz → M) : M := ∑ z : ZMod Lz, ∑ x : ZMod Lx, c ((x, 0, z), 1)
def fluxZ [NeZero Lx] [NeZero Ly] (c : E Lx Ly Lz → M) : M := ∑ x : ZMod Lx, ∑ y : ZMod Ly, c ((x, y, 0), 2)

/-- Canonical divergence-free 1-cycle representative with fluxes `(hx, hy, hz) ∈ M³`. -/
def canonCycle (hx hy hz : M) : E Lx Ly Lz → M
  | ((_, y, z), 0) => if y = -1 ∧ z = -1 then hx else 0
  | ((x, _, z), 1) => if x = -1 ∧ z = -1 then hy else 0
  | ((x, y, _), 2) => if x = -1 ∧ y = -1 then hz else 0

lemma div_canonCycle (hx hy hz : M) : div (canonCycle (Lx := Lx) (Ly := Ly) (Lz := Lz) hx hy hz) = 0 := by
  funext ⟨x, y, z⟩; simp only [div, Fin.sum_univ_three, canonCycle, stepBack, Pi.zero_apply]; abel
lemma fluxX_add [NeZero Ly] [NeZero Lz] (c₁ c₂ : E Lx Ly Lz → M) : fluxX (c₁ + c₂) = fluxX c₁ + fluxX c₂ := by
  simp [fluxX, Finset.sum_add_distrib]
lemma fluxY_add [NeZero Lx] [NeZero Lz] (c₁ c₂ : E Lx Ly Lz → M) : fluxY (c₁ + c₂) = fluxY c₁ + fluxY c₂ := by
  simp [fluxY, Finset.sum_add_distrib]
lemma fluxZ_add [NeZero Lx] [NeZero Ly] (c₁ c₂ : E Lx Ly Lz → M) : fluxZ (c₁ + c₂) = fluxZ c₁ + fluxZ c₂ := by
  simp [fluxZ, Finset.sum_add_distrib]

lemma sum_zmod_sub_back {L : ℕ} [NeZero L] (g : ZMod L → M) : (∑ t : ZMod L, (g t - g (t - 1))) = 0 := by
  rw [Finset.sum_sub_distrib,
    Fintype.sum_equiv (Equiv.subRight (1 : ZMod L)) (fun t => g (t - 1)) g fun _ => rfl, sub_self]

private lemma double_sum_telesc {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]
    (a b : ZMod L₁ → ZMod L₂ → M) :
    (∑ i : ZMod L₁, ∑ j : ZMod L₂, (a i j - a (i - 1) j + b i (j - 1) - b i j)) = 0 := by
  have h1 : (∑ i : ZMod L₁, ∑ j : ZMod L₂, (a i j - a (i - 1) j)) = 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ => sum_zmod_sub_back fun i => a i j
  have h2 : (∑ i : ZMod L₁, ∑ j : ZMod L₂, (b i j - b i (j - 1))) = 0 :=
    Finset.sum_eq_zero fun i _ => sum_zmod_sub_back fun j => b i j
  have heq : (∑ i : ZMod L₁, ∑ j : ZMod L₂, (a i j - a (i - 1) j + b i (j - 1) - b i j)) =
      (∑ i : ZMod L₁, ∑ j : ZMod L₂, (a i j - a (i - 1) j)) -
      (∑ i : ZMod L₁, ∑ j : ZMod L₂, (b i j - b i (j - 1))) := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by abel
  rw [heq, h1, h2, sub_self]

lemma fluxX_bdry2 [NeZero Ly] [NeZero Lz] (f : P Lx Ly Lz → M) : fluxX (bdry2 f) = 0 :=
  double_sum_telesc (fun y z => f ((0, y, z), 2)) (fun y z => f ((0, y, z), 1))
lemma fluxY_bdry2 [NeZero Lx] [NeZero Lz] (f : P Lx Ly Lz → M) : fluxY (bdry2 f) = 0 :=
  double_sum_telesc (fun z x => f ((x, 0, z), 0)) (fun z x => f ((x, 0, z), 2))
lemma fluxZ_bdry2 [NeZero Lx] [NeZero Ly] (f : P Lx Ly Lz → M) : fluxZ (bdry2 f) = 0 :=
  double_sum_telesc (fun x y => f ((x, y, 0), 1)) (fun x y => f ((x, y, 0), 0))

lemma fluxX_canonCycle [NeZero Ly] [NeZero Lz] (hx hy hz : M) :
    fluxX (canonCycle (Lx := Lx) (Ly := Ly) (Lz := Lz) hx hy hz) = hx := by
  rw [fluxX, Finset.sum_eq_single (-1 : ZMod Ly) (fun y _ h => Finset.sum_eq_zero fun z _ => by simp [canonCycle, h])
    (by simp), Finset.sum_eq_single (-1 : ZMod Lz) (fun z _ h => by simp [canonCycle, h]) (by simp)]; simp [canonCycle]
lemma fluxY_canonCycle [NeZero Lx] [NeZero Lz] (hx hy hz : M) :
    fluxY (canonCycle (Lx := Lx) (Ly := Ly) (Lz := Lz) hx hy hz) = hy := by
  rw [fluxY, Finset.sum_eq_single (-1 : ZMod Lz) (fun z _ h => Finset.sum_eq_zero fun x _ => by simp [canonCycle, h])
    (by simp), Finset.sum_eq_single (-1 : ZMod Lx) (fun x _ h => by simp [canonCycle, h]) (by simp)]; simp [canonCycle]
lemma fluxZ_canonCycle [NeZero Lx] [NeZero Ly] (hx hy hz : M) :
    fluxZ (canonCycle (Lx := Lx) (Ly := Ly) (Lz := Lz) hx hy hz) = hz := by
  rw [fluxZ, Finset.sum_eq_single (-1 : ZMod Lx) (fun x _ h => Finset.sum_eq_zero fun y _ => by simp [canonCycle, h])
    (by simp), Finset.sum_eq_single (-1 : ZMod Ly) (fun y _ h => by simp [canonCycle, h]) (by simp)]; simp [canonCycle]

lemma zmod_const_of_back {L : ℕ} [NeZero L] {α : Type*} (f : ZMod L → α)
    (hstep : ∀ t : ZMod L, f t = f (t - 1)) (t : ZMod L) : f t = f 0 := by
  have hforw : ∀ u : ZMod L, f (u + 1) = f u := fun u => by simpa using hstep (u + 1)
  have hnat : ∀ n : ℕ, f (n : ZMod L) = f 0 := fun n => by
    induction n with | zero => simp | succ n ih => rw [Nat.cast_succ, hforw, ih]
  simpa [ZMod.natCast_zmod_val] using hnat t.val

/-- Prefix sum helper on `ZMod L` for spanning-tree homology/cohomology decompositions. -/
def prefSum {L : ℕ} (g : ZMod L → M) (t : ZMod L) : M := ∑ i ∈ Finset.range t.val, g (i : ZMod L)

lemma prefSum_step {L : ℕ} [NeZero L] (hL : 2 ≤ L) (g : ZMod L → M) (t : ZMod L) :
    g t + (prefSum g t - prefSum g (t + 1)) = if t = -1 then ∑ u : ZMod L, g u else 0 := by
  have h1val : (1 : ZMod L).val = 1 := by rw [ZMod.val_one'']; omega
  by_cases hlt : t.val + 1 < L
  · have hval : (t + 1).val = t.val + 1 := by rw [ZMod.val_add, h1val, Nat.mod_eq_of_lt hlt]
    have hne : t ≠ -1 := fun h => by
      have h0 : (t + 1).val = 0 := by simp [h]
      omega
    rw [if_neg hne]; unfold prefSum; rw [hval, Finset.sum_range_succ, ZMod.natCast_zmod_val]; abel
  · have hlt' := ZMod.val_lt t; have heq : t.val + 1 = L := by omega
    have ht1 : t + 1 = 0 := by
      simpa [Nat.cast_add, ZMod.natCast_zmod_val] using (by rw [heq, ZMod.natCast_self] : ((t.val + 1 : ℕ) : ZMod L) = 0)
    rw [if_pos (eq_neg_of_add_eq_zero_left ht1), ht1]; unfold prefSum
    rw [ZMod.val_zero, Finset.range_zero, Finset.sum_empty, sub_zero, add_comm]
    conv_lhs => rhs; rw [← ZMod.natCast_zmod_val t]
    rw [← Finset.sum_range_succ, heq]
    cases L with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ n =>
      rw [← Finset.sum_congr rfl fun u (_ : u ∈ Finset.univ) => congrArg g (ZMod.natCast_zmod_val u)]
      exact (Fin.sum_univ_eq_sum_range (fun i => g (i : ZMod (n + 1))) (n + 1)).symm

/-- **Exact 3D Homology Decomposition (`H₁(T³; M) ≃ M³`):** every divergence-free 1-cycle `c` on
`T³(Lx, Ly, Lz)` (`2 ≤ Lx, Ly, Lz`) differs from `canonCycle (fluxX c) (fluxY c) (fluxZ c)` by
an explicit plaquette boundary `bdry2 f`. -/
theorem exists_bdry2_of_div_zero [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    {c : E Lx Ly Lz → M} (hc : div c = 0) :
    ∃ f : P Lx Ly Lz → M, c = canonCycle (fluxX c) (fluxY c) (fluxZ c) + bdry2 f := by
  let f1 : P Lx Ly Lz → M
    | ((x, y, z), 1) => prefSum (fun z' => c ((x, y, z'), 0)) (z + 1)
    | ((x, y, z), 0) => -prefSum (fun z' => c ((x, y, z'), 1)) (z + 1)
    | (_, 2) => 0
  let c1 : E Lx Ly Lz → M := c + bdry2 f1
  have hc1_div : div c1 = 0 := by rw [div_add, hc, div_bdry2, add_zero]
  have hc1_0 : ∀ x y z, c1 ((x, y, z), 0) = if z = -1 then ∑ z', c ((x, y, z'), 0) else 0 := fun x y z => by
    simpa [c1, bdry2, plaqDirs, stepBack, f1, sub_add_cancel] using prefSum_step hLz (fun z' => c ((x, y, z'), 0)) z
  have hc1_1 : ∀ x y z, c1 ((x, y, z), 1) = if z = -1 then ∑ z', c ((x, y, z'), 1) else 0 := fun x y z => by
    rw [show c1 ((x, y, z), 1) = c ((x, y, z), 1) + (prefSum (fun z' => c ((x, y, z'), 1)) z -
        prefSum (fun z' => c ((x, y, z'), 1)) (z + 1)) by simp only [c1, Pi.add_apply, bdry2, plaqDirs, stepBack, f1, sub_add_cancel]; abel]
    exact prefSum_step hLz (fun z' => c ((x, y, z'), 1)) z
  have hc1_2_const : ∀ x y z, c1 ((x, y, z), 2) = c1 ((x, y, 0), 2) := fun x y z =>
    zmod_const_of_back (fun z' => c1 ((x, y, z'), 2)) (fun z' => by
      by_cases hz : z' = -1
      · have hsum := sum_zmod_sub_back fun z'' : ZMod Lz => c1 ((x, y, z''), 2)
        rw [Finset.sum_eq_single (-1 : ZMod Lz) (fun z'' _ hne => by
          have hd := congrFun hc1_div (x, y, z'')
          simp only [div, Fin.sum_univ_three, stepBack, Pi.zero_apply, hc1_0, hc1_1, if_neg hne] at hd; simpa using hd) (by simp)] at hsum
        rw [hz]; exact sub_eq_zero.mp hsum
      · have hd := congrFun hc1_div (x, y, z')
        simp only [div, Fin.sum_univ_three, stepBack, Pi.zero_apply, hc1_0, hc1_1, if_neg hz] at hd; exact sub_eq_zero.mp (by simpa using hd)) z
  let f2 : P Lx Ly Lz → M
    | ((x, y, _), 1) => -prefSum (fun x' => c1 ((x', y, 0), 2)) (x + 1)
    | ((x, y, _), 0) => if x = -1 then prefSum (fun y' => ∑ x', c1 ((x', y', 0), 2)) (y + 1) else 0
    | (_, 2) => 0
  let c2 : E Lx Ly Lz → M := c1 + bdry2 f2
  have hc2_div : div c2 = 0 := by rw [div_add, hc1_div, div_bdry2, add_zero]
  have hc2_0 : ∀ x y z, c2 ((x, y, z), 0) = c1 ((x, y, z), 0) := fun x y z => by simp only [c2, Pi.add_apply, bdry2, plaqDirs, stepBack, f2]; abel
  have hc2_1 : ∀ x y z, c2 ((x, y, z), 1) = c1 ((x, y, z), 1) := fun x y z => by simp only [c2, Pi.add_apply, bdry2, plaqDirs, stepBack, f2]; abel
  have hc2_2 : ∀ x y z, c2 ((x, y, z), 2) = if x = -1 ∧ y = -1 then fluxZ c else 0 := fun x y z => by
    have hfz : (∑ x' : ZMod Lx, ∑ y' : ZMod Ly, c1 ((x', y', 0), 2)) = fluxZ c := by change fluxZ c1 = fluxZ c; simp [c1, fluxZ_add, fluxZ_bdry2]
    rw [show c2 ((x, y, z), 2) = (c1 ((x, y, 0), 2) + (prefSum (fun x' => c1 ((x', y, 0), 2)) x - prefSum (fun x' => c1 ((x', y, 0), 2)) (x + 1))) +
        if x = -1 then (prefSum (fun y' => ∑ x', c1 ((x', y', 0), 2)) y - prefSum (fun y' => ∑ x', c1 ((x', y', 0), 2)) (y + 1)) else 0 by
      simp only [c2, Pi.add_apply, bdry2, plaqDirs, stepBack, f2, hc1_2_const x y z, sub_add_cancel]; split_ifs <;> abel,
      prefSum_step hLx (fun x' => c1 ((x', y, 0), 2)) x]
    by_cases hx : x = -1
    · rw [if_pos hx, if_pos hx, prefSum_step hLy (fun y' => ∑ x', c1 ((x', y', 0), 2)) y, Finset.sum_comm, hfz]; by_cases hy : y = -1 <;> simp [hx, hy]
    · simp [hx]
  let S0 : ZMod Lx → ZMod Ly → M := fun x y => ∑ z', c ((x, y, z'), 0)
  let f3 : P Lx Ly Lz → M
    | ((x, y, z), 2) => if z = -1 then -prefSum (fun y' => S0 x y') (y + 1) else 0
    | _ => 0
  let c3 : E Lx Ly Lz → M := c2 + bdry2 f3
  have hc3_div : div c3 = 0 := by rw [div_add, hc2_div, div_bdry2, add_zero]
  have hc3_2 : ∀ x y z, c3 ((x, y, z), 2) = if x = -1 ∧ y = -1 then fluxZ c else 0 := fun x y z => by
    simp only [c3, Pi.add_apply, bdry2, plaqDirs, stepBack, f3, hc2_2]; abel
  have hc3_0 : ∀ x y z, c3 ((x, y, z), 0) = if y = -1 ∧ z = -1 then fluxX c else 0 := fun x y z => by
    by_cases hz : z = -1
    · subst hz
      rw [show c3 ((x, y, -1), 0) = S0 x y + (prefSum (fun y' => S0 x y') y - prefSum (fun y' => S0 x y') (y + 1)) by
        simp only [c3, Pi.add_apply, bdry2, plaqDirs, stepBack, f3, hc2_0, hc1_0, ↓reduceIte, sub_add_cancel]; change S0 x y + _ = _; abel,
        prefSum_step hLy (fun y' => S0 x y') y]
      have hfx : (∑ y' : ZMod Ly, S0 x y') = fluxX c :=
        zmod_const_of_back (fun x' => ∑ y', S0 x' y') (fun x' => by
          have hsum : (∑ y' : ZMod Ly, ∑ z' : ZMod Lz, div c (x', y', z')) = 0 := by simp [hc]
          have hy0 : (∑ y' : ZMod Ly, ∑ z' : ZMod Lz, (c ((x', y', z'), 1) - c ((x', y' - 1, z'), 1))) = 0 := by
            rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun z' _ => sum_zmod_sub_back fun y' => c ((x', y', z'), 1)
          have hz0 : (∑ y' : ZMod Ly, ∑ z' : ZMod Lz, (c ((x', y', z'), 2) - c ((x', y', z' - 1), 2))) = 0 :=
            Finset.sum_eq_zero fun y' _ => sum_zmod_sub_back fun z' => c ((x', y', z'), 2)
          simp only [div, Fin.sum_univ_three, stepBack, Finset.sum_add_distrib, hy0, hz0, add_zero] at hsum
          simp only [Finset.sum_sub_distrib] at hsum; exact sub_eq_zero.mp hsum) x
      rw [hfx]; by_cases hy : y = -1 <;> simp [hy]
    · rw [if_neg (fun h => hz h.2)]; simp only [c3, Pi.add_apply, bdry2, plaqDirs, stepBack, f3, hc2_0, hc1_0, if_neg hz]; abel
  have hc3_1_zero : ∀ x y z, z ≠ -1 → c3 ((x, y, z), 1) = 0 := fun x y z hz => by
    simp only [c3, Pi.add_apply, bdry2, plaqDirs, stepBack, f3, hc2_1, hc1_1, if_neg hz]; abel
  have hc3_1_constY : ∀ x y, c3 ((x, y, -1), 1) = c3 ((x, 0, -1), 1) := fun x y =>
    zmod_const_of_back (fun y' => c3 ((x, y', -1), 1)) (fun y' => by
      have hd := congrFun hc3_div (x, y', -1)
      simp only [div, Fin.sum_univ_three, stepBack, Pi.zero_apply, hc3_0, hc3_2, sub_self, zero_add, add_zero] at hd; exact sub_eq_zero.mp hd) y
  let f4 : P Lx Ly Lz → M
    | ((x, _, z), 2) => if z = -1 then prefSum (fun x' => c3 ((x', 0, -1), 1)) (x + 1) else 0
    | _ => 0
  let c4 : E Lx Ly Lz → M := c3 + bdry2 f4
  have hc4_eq : c4 = canonCycle (fluxX c) (fluxY c) (fluxZ c) := by
    funext ⟨⟨x, y, z⟩, μ⟩; fin_cases μ
    · exact (by simp only [c4, Pi.add_apply, bdry2, plaqDirs, stepBack, f4]; abel : c4 ((x, y, z), 0) = c3 ((x, y, z), 0)).trans (hc3_0 x y z)
    · by_cases hz : z = -1
      · subst hz
        have hfy : (∑ x' : ZMod Lx, c3 ((x', 0, -1), 1)) = fluxY c := by
          rw [← (by simp [c3, c2, c1, fluxY_add, fluxY_bdry2] : fluxY c3 = fluxY c)]
          exact (Finset.sum_eq_single (-1 : ZMod Lz) (fun z' _ hz' => Finset.sum_eq_zero fun x' _ => hc3_1_zero x' 0 z' hz') (by simp)).symm
        change c4 ((x, y, -1), 1) = if x = -1 ∧ (-1 : ZMod Lz) = -1 then fluxY c else 0
        rw [show c4 ((x, y, -1), 1) = c3 ((x, 0, -1), 1) + (prefSum (fun x' => c3 ((x', 0, -1), 1)) x - prefSum (fun x' => c3 ((x', 0, -1), 1)) (x + 1)) by
          simp only [c4, Pi.add_apply, bdry2, plaqDirs, stepBack, f4, hc3_1_constY x y, sub_add_cancel]; abel,
          prefSum_step hLx (fun x' => c3 ((x', 0, -1), 1)) x, hfy]; by_cases hx : x = -1 <;> simp [hx]
      · change c4 ((x, y, z), 1) = if x = -1 ∧ z = -1 then fluxY c else 0
        rw [show c4 ((x, y, z), 1) = c3 ((x, y, z), 1) by simp only [c4, Pi.add_apply, bdry2, plaqDirs, stepBack, f4, if_neg hz]; abel,
          hc3_1_zero x y z hz, if_neg (fun h' => hz h'.2)]
    · exact (by simp only [c4, Pi.add_apply, bdry2, plaqDirs, stepBack, f4]; abel : c4 ((x, y, z), 2) = c3 ((x, y, z), 2)).trans (hc3_2 x y z)
  refine ⟨-(f1 + f2 + f3 + f4), ?_⟩
  rw [bdry2_neg, ← (by simpa [c4, c3, c2, c1, bdry2_add, add_assoc] using hc4_eq : c + bdry2 (f1 + f2 + f3 + f4) = canonCycle (fluxX c) (fluxY c) (fluxZ c))]; abel

end ChainComplex

end EverythingIsALie.TQFT.WalkerWang3D
