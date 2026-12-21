/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.General.GroupCharacters
import EverythingIsALie.CompactLie.General.TorusWeylBase
import Mathlib.LinearAlgebra.Vandermonde

/-!
# General-Rank Compact `SU(N)` Weyl Denominator, Orthogonality, Center `N`-ality, and Pieri Rule

All-rank (`N ≥ 2`) compact `SU(N)` torus integration and Weyl character theory:
1. Maximal torus `T^{N-1} ⊂ SU(N)` and center generator `suNCenterZeta N ∈ Z(SU(N)) ≅ ℤ_N`.
2. All-rank `CompactWeylData (N - 1)` instance `suNCompactWeylData`, exact `N(N-1)/2`-positive-root
   Vandermonde factorization of `suNWeylDenom` via `Matrix.det_vandermonde`, and all-rank
   `(N - 1)`-dimensional Weyl-measure orthogonality derived from `compact_weylAlt_orthogonality`.
3. All-rank `ℤ_N` center `N`-ality and `PSU(N)` descent (`N ∣ ∑ λ_i`), all-rank fundamental Pieri
   rule with collision vanishing, and concrete `CompactSU N` bridges (`1, N, N̄, Λ², Sym², adj`)
   with all-rank `(N - 1)`-dimensional Weyl-measure orthonormality.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix BigOperators
noncomputable section

private abbrev eI (k : ℤ) (θ : ℝ) : ℂ := Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)
private lemma star_eI (k : ℤ) (t : ℝ) : star (eI k t) = eI (-k) t := by unfold eI; rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
private lemma eI_mul (a b : ℤ) (t : ℝ) : eI a t * eI b t = eI (a + b) t := by unfold eI; rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma eI_add (k : ℤ) (s t : ℝ) : eI k (s + t) = eI k s * eI k t := by unfold eI; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-! ### 1. All-Rank Maximal Torus `T^{N-1} ⊂ SU(N)` and Center `Z(SU(N)) ≅ ℤ_N` -/

/-- Torus angles `(θ₀, …, θ_{N-2}, -∑ θ_j)`, eigenvalues, and maximal torus `T^{N-1} ⊂ SU(N)`. -/
def suNAngle (N : ℕ) (θ : Fin (N - 1) → ℝ) (i : Fin N) : ℝ := if h : i.1 < N - 1 then θ ⟨i.1, h⟩ else -∑ j : Fin (N - 1), θ j
theorem suNAngle_sum (N : ℕ) (θ : Fin (N - 1) → ℝ) : ∑ i : Fin N, suNAngle N θ i = 0 := by
  cases N with | zero => simp | succ k => rw [Fin.sum_univ_castSucc]; simp [suNAngle, fun j : Fin k => j.2]
private lemma suNAngle_zero (N : ℕ) (i : Fin N) : suNAngle N 0 i = 0 := by unfold suNAngle; split_ifs <;> simp
private lemma suNAngle_add (N : ℕ) (θ φ : Fin (N - 1) → ℝ) (i : Fin N) : suNAngle N (θ + φ) i = suNAngle N θ i + suNAngle N φ i := by
  unfold suNAngle; split_ifs <;> simp [Finset.sum_add_distrib]; ring
def suNTorusDiag (N : ℕ) (θ : Fin (N - 1) → ℝ) (i : Fin N) : ℂ := eI 1 (suNAngle N θ i)
theorem suNTorusDiag_prod (N : ℕ) (θ : Fin (N - 1) → ℝ) : ∏ i : Fin N, suNTorusDiag N θ i = 1 := by
  simp only [suNTorusDiag, eI, Int.cast_one, one_mul, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, suNAngle_sum, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
private lemma suNTorusDiag_mul_star (N : ℕ) (θ : Fin (N - 1) → ℝ) (i : Fin N) : suNTorusDiag N θ i * star (suNTorusDiag N θ i) = 1 := by
  simp only [suNTorusDiag, star_eI, eI_mul, add_neg_cancel]; simp [eI]
def suNTorus (N : ℕ) (θ : Fin (N - 1) → ℝ) : CompactSU N :=
  ⟨Matrix.diagonal (suNTorusDiag N θ), by
    rw [Matrix.mem_specialUnitaryGroup_iff]; refine ⟨?_, by rw [Matrix.det_diagonal]; exact suNTorusDiag_prod N θ⟩
    rw [Matrix.mem_unitaryGroup_iff]
    have hst : star (Matrix.diagonal (suNTorusDiag N θ)) = Matrix.diagonal fun i => star (suNTorusDiag N θ i) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal]
      · simp [Matrix.diagonal, hij, Ne.symm hij]
    rw [hst, Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simpa [Matrix.diagonal] using suNTorusDiag_mul_star N θ i
    · simp [Matrix.diagonal, hij]⟩
theorem suNTorus_zero (N : ℕ) : suNTorus N 0 = 1 := by ext i j; by_cases hij : i = j <;> simp [suNTorus, suNTorusDiag, suNAngle_zero, eI, hij]
theorem suNTorus_add (N : ℕ) (θ φ : Fin (N - 1) → ℝ) : suNTorus N (θ + φ) = suNTorus N θ * suNTorus N φ :=
  Subtype.ext <| by
    change Matrix.diagonal (suNTorusDiag N (θ + φ)) = Matrix.diagonal (suNTorusDiag N θ) * Matrix.diagonal (suNTorusDiag N φ)
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp [suNTorusDiag, suNAngle_add, eI_add]
    · simp [hij]

/-- Primitive `N`-th root of unity `ζ_N = e^{2πi/N}` and center generator `suNCenterZeta N ∈ Z(SU(N))`. -/
def suNZeta (N : ℕ) : ℂ := Complex.exp (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I)
def suNCenterZeta (N : ℕ) : CompactSU N := suNTorus N (fun _ => 2 * Real.pi / (N : ℝ))
private lemma suNTorusDiag_centerZeta {N : ℕ} (hN : 1 ≤ N) (i : Fin N) : suNTorusDiag N (fun _ => 2 * Real.pi / (N : ℝ)) i = suNZeta N := by
  unfold suNTorusDiag suNAngle suNZeta eI; rw [Int.cast_one, one_mul]; split_ifs with h
  · rfl
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : -(∑ _ : Fin (N - 1), (2 * Real.pi / (N : ℝ))) = 2 * Real.pi / (N : ℝ) - 2 * Real.pi := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]; field_simp [hN0]; ring
    rw [hsum, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, div_one]
theorem suNCenterZeta_val {N : ℕ} (hN : 1 ≤ N) : (suNCenterZeta N).1 = suNZeta N • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [suNCenterZeta, suNTorus, suNTorusDiag_centerZeta hN]
  · simp [suNCenterZeta, suNTorus, hij]
theorem suNCenterZeta_center {N : ℕ} (hN : 1 ≤ N) (U : CompactSU N) : suNCenterZeta N * U = U * suNCenterZeta N :=
  Subtype.ext <| by change (suNCenterZeta N).1 * U.1 = U.1 * (suNCenterZeta N).1; rw [suNCenterZeta_val hN, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
theorem suNCenterZeta_pow {N : ℕ} (hN : 1 ≤ N) : (suNCenterZeta N) ^ N = 1 :=
  Subtype.ext <| by
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hζ : (suNZeta N) ^ N = 1 := by
      rw [suNZeta, ← Complex.exp_nat_mul, show (N : ℂ) * (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) = 2 * Real.pi * Complex.I by push_cast; field_simp [hN0], Complex.exp_two_pi_mul_I]
    change ((suNCenterZeta N).1) ^ N = 1; rw [suNCenterZeta_val hN, smul_pow, one_pow, hζ, one_smul]
theorem suNZeta_pow_eq_one_iff {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : (suNZeta N) ^ k = 1 ↔ N ∣ k := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [suNZeta, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]; constructor
  · rintro ⟨m, hm⟩
    have hmulC : (k : ℂ) = (m : ℂ) * (N : ℂ) := (div_eq_iff hN0).mp <| mul_right_cancel₀ h2piI (by rw [← hm]; push_cast; ring)
    have hmulZ : (k : ℤ) = m * (N : ℤ) := by exact_mod_cast hmulC
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (by nlinarith : 0 ≤ m); exact ⟨q, by rw [mul_comm] at hmulZ; exact_mod_cast hmulZ⟩
  · rintro ⟨q, rfl⟩; exact ⟨(q : ℤ), by push_cast; field_simp [hN0]⟩
theorem suNCenterZeta_ne_one {N : ℕ} (hN : 2 ≤ N) : suNCenterZeta N ≠ 1 := fun h => by
  have h00 := congrFun (congrFun (congrArg Subtype.val h) ⟨0, by omega⟩) ⟨0, by omega⟩
  rw [suNCenterZeta_val (by omega)] at h00
  have hdvd : N ∣ 1 := (suNZeta_pow_eq_one_iff (by omega) 1).mp (by simpa using h00)
  have hle : N ≤ 1 := Nat.le_of_dvd one_pos hdvd; omega

/-! ### 3. All-Rank Weyl Alternating Sum, Vandermonde Denominator, and `(N - 1)`D Orthogonality -/

/-- All-rank `SU(N)` Weyl alternating sum `A_s`, shifted trivial weight `ρ`, and denominator `Δ`. -/
def suNWeylAlt (N : ℕ) (s : Fin N → ℕ) (θ : Fin (N - 1) → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, Complex.exp (((s (σ i) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I)
def suNRho (N : ℕ) : Fin N → ℕ := fun i => N - 1 - i.1
def suNWeylDenom (N : ℕ) (θ : Fin (N - 1) → ℝ) : ℂ := suNWeylAlt N (suNRho N) θ
private def suNAltMat (N : ℕ) (s : Fin N → ℕ) (x : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => x i ^ s j
private lemma suNAltMat_det (N : ℕ) (s : Fin N → ℕ) (x : Fin N → ℂ) :
    (suNAltMat N s x).det = ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, x i ^ s (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]; exact Finset.sum_congr rfl fun σ _ => by simp [suNAltMat, Units.smul_def, zsmul_eq_mul]
private lemma suNWeylAlt_eq_det (N : ℕ) (s : Fin N → ℕ) (θ : Fin (N - 1) → ℝ) : suNWeylAlt N s θ = (suNAltMat N s (suNTorusDiag N θ)).det := by
  rw [suNAltMat_det]; unfold suNWeylAlt
  refine Finset.sum_congr rfl fun σ _ => congrArg _ <| Finset.prod_congr rfl fun i _ => ?_
  simp only [suNTorusDiag, eI, Int.cast_one, one_mul, ← Complex.exp_nat_mul, Int.cast_natCast]; congr 1; ring

/-- **All-Rank Vandermonde Factorization:** `suNWeylDenom N θ = ∏_{i < j} (x_i - x_j)` for all `N`. -/
theorem suNWeylDenom_eq_vandermonde (N : ℕ) (θ : Fin (N - 1) → ℝ) :
    suNWeylDenom N θ = ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·), (suNTorusDiag N θ i - suNTorusDiag N θ j) := by
  let x := suNTorusDiag N θ
  have hsub : (suNAltMat N (suNRho N) x).submatrix Fin.revPerm Fin.revPerm = Matrix.vandermonde (x ∘ Fin.rev) := by
    ext i j; simp only [Matrix.submatrix_apply, suNAltMat, Matrix.of_apply, suNRho, Matrix.vandermonde_apply, Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]; congr 1; omega
  rw [suNWeylDenom, suNWeylAlt_eq_det, ← Matrix.det_submatrix_equiv_self Fin.revPerm, hsub, Matrix.det_vandermonde]; simp only [Function.comp_apply]
  have hpair (f : Fin N → Fin N → ℂ) : ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·), f i j = ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2), f p.1 p.2 := by
    rw [(Finset.prod_sigma Finset.univ (fun i : Fin N => Finset.univ.filter (i < ·)) (fun a : Σ _ : Fin N, Fin N => f a.1 a.2)).symm]
    exact Finset.prod_bij (fun a _ => (a.1, a.2)) (fun a ha => by simpa using ha)
      (fun _ _ _ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))) (fun p hp => ⟨⟨p.1, p.2⟩, by simpa using hp, rfl⟩) (fun _ _ => rfl)
  have hIoi : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x (Fin.rev j) - x (Fin.rev i))) = ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·), (x (Fin.rev j) - x (Fin.rev i)) :=
    Finset.prod_congr rfl fun i _ => Finset.prod_congr (by ext j; simp) fun _ _ => rfl
  rw [hIoi, hpair, hpair]
  let e : Fin N × Fin N ≃ Fin N × Fin N := (Equiv.prodComm (Fin N) (Fin N)).trans (Equiv.prodCongr Fin.revPerm Fin.revPerm)
  exact Finset.prod_equiv e (fun p => by simp [e, Fin.rev_lt_rev]) (fun p _ => by simp [e, x])

private def suNExt (N : ℕ) (v : Fin (N - 1) → ℤ) (i : Fin N) : ℤ := if h : i.1 < N - 1 then v ⟨i.1, h⟩ else 0
private def suNAct (N : ℕ) (hN : 1 ≤ N) (σ : Equiv.Perm (Fin N)) (v : Fin (N - 1) → ℤ) (j : Fin (N - 1)) : ℤ :=
  suNExt N v (σ.symm ⟨j.1, by omega⟩) - suNExt N v (σ.symm ⟨N - 1, by omega⟩)
private lemma suNExt_act (N : ℕ) (hN : 1 ≤ N) (σ : Equiv.Perm (Fin N)) (v : Fin (N - 1) → ℤ) (i : Fin N) :
    suNExt N (suNAct N hN σ v) i = suNExt N v (σ.symm i) - suNExt N v (σ.symm ⟨N - 1, by omega⟩) := by
  by_cases h : i.1 < N - 1
  · simp only [suNExt, h, ↓reduceDIte, suNAct]
  · simp only [suNExt, h, ↓reduceDIte]; rw [show i = (⟨N - 1, by omega⟩ : Fin N) from Fin.ext (by dsimp; omega), sub_self]
private def suNSimpleCoroots (N : ℕ) (i j : Fin (N - 1)) : ℤ := if j.1 = i.1 then 1 else if j.1 = i.1 + 1 then -1 else 0
private lemma suNSimpleCoroots_dot (N : ℕ) (i : Fin (N - 1)) (v : Fin (N - 1) → ℤ) :
    suNSimpleCoroots N i ⬝ᵥ v = if h : i.1 + 1 < N - 1 then v i - v ⟨i.1 + 1, h⟩ else v i := by
  have hterm (j : Fin (N - 1)) : suNSimpleCoroots N i j * v j =
      (if j = i then v j else 0) + (if h : i.1 + 1 < N - 1 then if j = ⟨i.1 + 1, h⟩ then -v j else 0 else 0) := by
    unfold suNSimpleCoroots; split_ifs <;> (simp_all [Fin.ext_iff]; try omega)
  simp only [dotProduct, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs with h
  · simp [sub_eq_add_neg]
  · simp
private lemma suNStrictDom_iff_strictAnti {N : ℕ} (hN : 1 ≤ N) (v : Fin (N - 1) → ℤ) :
    (∀ i : Fin (N - 1), 0 < suNSimpleCoroots N i ⬝ᵥ v) ↔ StrictAnti (suNExt N v) := by
  refine ⟨fun h => ?_, fun h i => ?_⟩
  · have h1step (a b : Fin N) (hab : a.1 + 1 = b.1) : suNExt N v b < suNExt N v a := by
      have hlt : a.1 < N - 1 := by omega
      have hi := h ⟨a.1, hlt⟩; rw [suNSimpleCoroots_dot] at hi; dsimp only at hi
      unfold suNExt; simp only [hlt, ↓reduceDIte]
      split_ifs at hi with h1
      · have hbt : b.1 < N - 1 := by omega
        rw [dif_pos hbt, show (⟨b.1, hbt⟩ : Fin (N - 1)) = ⟨a.1 + 1, h1⟩ from Fin.ext (by dsimp; omega)]; omega
      · rw [dif_neg (by omega : ¬b.1 < N - 1)]; omega
    have hstep : ∀ d : ℕ, ∀ a b : Fin N, a.1 + d + 1 = b.1 → suNExt N v b < suNExt N v a := fun d => by
      induction d with
      | zero => intro a b hab; exact h1step a b (by omega)
      | succ d ih =>
        intro a b hab
        let mid : Fin N := ⟨a.1 + d + 1, by omega⟩
        exact lt_trans (h1step mid b (by dsimp [mid]; omega)) (ih a mid rfl)
    intro a b hab; exact hstep (b.1 - a.1 - 1) a b (by omega)
  · rw [suNSimpleCoroots_dot]; split_ifs with h1
    · have := h (show (⟨i.1, by omega⟩ : Fin N) < ⟨i.1 + 1, by omega⟩ from Nat.lt_succ_self i.1); simpa [suNExt, i.2, h1] using this
    · have := h (show (⟨i.1, by omega⟩ : Fin N) < ⟨N - 1, by omega⟩ from by change i.1 < N - 1; omega); simpa [suNExt, i.2] using this
private lemma strictMono_perm_eq_id {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : StrictMono π) : ∀ i : Fin n, π i = i := by
  have hge (e : Equiv.Perm (Fin n)) (he : StrictMono e) : ∀ (m : ℕ) (hm : m < n), m ≤ (e ⟨m, hm⟩).1 := fun m => by
    induction m with | zero => intro _; exact Nat.zero_le _ | succ r ih =>
      intro hr; have h1 := ih (by omega); have h2 : (e ⟨r, by omega⟩).1 < (e ⟨r + 1, hr⟩).1 := he (show (⟨r, by omega⟩ : Fin n) < ⟨r + 1, hr⟩ from Nat.lt_succ_self r); omega
  have hsymm : StrictMono π.symm := fun _ _ hab => by by_contra h; exact not_lt.mpr (hπ.monotone (not_lt.mp h)) (by simpa using hab)
  intro i; exact Fin.ext (Nat.le_antisymm (by simpa using hge π.symm hsymm (π i).1 (π i).2) (hge π hπ i.1 i.2))

/-- **All-Rank `SU(N)` (`A_{N-1}`) Weyl Data Instance** (`|W(A_{N-1})| = N!`, rank `N - 1`). -/
def suNCompactWeylData (N : ℕ) (hN : 1 ≤ N) : CompactWeylData (N - 1) where
  W := Equiv.Perm (Fin N)
  action :=
    { smul := suNAct N hN
      one_smul := fun v => funext fun j => by change suNAct N hN 1 v j = v j; simp [suNAct, suNExt, Equiv.Perm.one_def, j.2]
      mul_smul := fun σ τ v => funext fun j => by change suNAct N hN (σ * τ) v j = suNAct N hN σ (suNAct N hN τ v) j; simp only [suNAct, Equiv.Perm.mul_def, Equiv.symm_trans_apply, suNExt_act]; ring }
  smul_add σ x y := funext fun j => by
    have he (i : Fin N) : suNExt N (x + y) i = suNExt N x i + suNExt N y i := by unfold suNExt; split_ifs <;> simp
    change suNAct N hN σ (x + y) j = suNAct N hN σ x j + suNAct N hN σ y j; simp only [suNAct, he]; ring
  sign := Equiv.Perm.sign
  simpleCoroots := suNSimpleCoroots N
  chamber_disjoint s₁ s₂ hs₁ hs₂ σ hσ := by
    change suNAct N hN σ s₁ = s₂ at hσ
    have ha₁ := (suNStrictDom_iff_strictAnti hN s₁).mp hs₁; have ha₂ := (suNStrictDom_iff_strictAnti hN s₂).mp hs₂
    let last : Fin N := ⟨N - 1, by omega⟩; let d : ℤ := suNExt N s₁ (σ.symm last)
    have hlast0 (v : Fin (N - 1) → ℤ) : suNExt N v last = 0 := by simp [suNExt, last]
    have hall (i : Fin N) : suNExt N s₁ (σ.symm i) = suNExt N s₂ i + d := by
      have h := congrFun (congrArg (suNExt N) hσ) i; rw [suNExt_act] at h; dsimp only [d, last]; omega
    have hnn (v : Fin (N - 1) → ℤ) (hv : StrictAnti (suNExt N v)) (i : Fin N) : 0 ≤ suNExt N v i := by
      by_cases hi : i = last; · subst hi; rw [hlast0]
      · have := hv (lt_of_le_of_ne (show i ≤ last from Fin.le_def.mpr (by dsimp [last]; omega)) hi); rw [hlast0] at this; omega
    have hd0 : d = 0 := le_antisymm
      (by have h := hall (σ last); rw [Equiv.symm_apply_apply, hlast0] at h; have := hnn s₂ ha₂ (σ last); omega)
      (hnn s₁ ha₁ (σ.symm last))
    have hrel (i : Fin N) : suNExt N s₁ (σ.symm i) = suNExt N s₂ i := by rw [hall i, hd0, add_zero]
    have hσ1 : σ = 1 := Equiv.symm_bijective.injective <| Equiv.ext <| strictMono_perm_eq_id fun u v huv =>
      ha₁.lt_iff_gt.mp (by rw [hrel u, hrel v]; exact ha₂ huv)
    subst hσ1; exact ⟨funext fun j => by have := hrel ⟨j.1, by omega⟩; simpa [Equiv.Perm.one_def, suNExt, j.2] using this, rfl⟩

/-- Exact identification of `suNWeylAlt N s` with `weylAlt (suNCompactWeylData N hN)` when `s (N - 1) = 0`. -/
theorem suNWeylAlt_eq_weylAlt {N : ℕ} (hN : 1 ≤ N) {s : Fin N → ℕ} (h0 : s ⟨N - 1, by omega⟩ = 0) (θ : Fin (N - 1) → ℝ) :
    suNWeylAlt N s θ = weylAlt (suNCompactWeylData N hN) (fun j => (s ⟨j.1, by omega⟩ : ℤ)) θ := by
  let v : Fin (N - 1) → ℤ := fun j => (s ⟨j.1, by omega⟩ : ℤ)
  have hext (i : Fin N) : suNExt N v i = (s i : ℤ) := by
    unfold suNExt; split_ifs with h; · rfl
    · rw [show i = ⟨N - 1, by omega⟩ from Fin.ext (by dsimp; omega), h0]; rfl
  cases N with | zero => omega | succ k =>
  unfold suNWeylAlt weylAlt
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin (k + 1)))) _ _ fun σ => ?_
  have hsgn : Equiv.Perm.sign σ⁻¹ = Equiv.Perm.sign σ := by rw [map_inv]; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  change ((Equiv.Perm.sign σ : ℤ) : ℂ) * _ = ((Equiv.Perm.sign σ⁻¹ : ℤ) : ℂ) * torusChar k (suNAct (k + 1) hN σ⁻¹ v) θ
  congr 1
  · exact congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) hsgn.symm
  · unfold torusChar; simp only [← Complex.exp_sum, ← Finset.sum_mul]; congr 2; rw [Fin.sum_univ_castSucc]
    have hcast (j : Fin k) : suNAngle (k + 1) θ j.castSucc = θ j := by simp [suNAngle, j.2]
    have hlast : suNAngle (k + 1) θ (Fin.last k) = -∑ j : Fin k, θ j := by simp [suNAngle]
    simp only [hcast, hlast, Complex.ofReal_neg, Complex.ofReal_sum, mul_neg, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hact : suNAct (k + 1) hN σ⁻¹ v j = (s (σ j.castSucc) : ℤ) - (s (σ (Fin.last k)) : ℤ) := by simp only [suNAct, hext]; rfl
    rw [hact]; push_cast; ring

/-- Strict dominance of shifted `SU(N)` weights `s` with `s (N - 1) = 0` in `suNCompactWeylData N hN`. -/
theorem suNCompactWeylData_isStrictDom {N : ℕ} (hN : 1 ≤ N) {s : Fin N → ℕ}
    (hs : StrictAnti s) (h0 : s ⟨N - 1, by omega⟩ = 0) :
    (suNCompactWeylData N hN).IsStrictDom (fun j => (s ⟨j.1, by omega⟩ : ℤ)) :=
  (suNStrictDom_iff_strictAnti hN _).mpr fun a b hab => by
    have he (i : Fin N) : suNExt N (fun j => (s ⟨j.1, by omega⟩ : ℤ)) i = (s i : ℤ) := by
      unfold suNExt; split_ifs with h; rfl; rw [show i = ⟨N - 1, by omega⟩ from Fin.ext (by dsimp; omega), h0]; rfl
    rw [he, he]; exact Int.ofNat_lt.mpr (hs hab)

/-- **All-Rank `(N - 1)`-Dimensional Weyl-Measure Orthogonality for `SU(N)` (`N ≥ 1`),**
derived directly from `compact_weylAlt_orthogonality (suNCompactWeylData N hN)`. -/
theorem suN_weylAlt_orthogonality {N : ℕ} (hN : 1 ≤ N) {s₁ s₂ : Fin N → ℕ}
    (hs₁ : StrictAnti s₁) (hs₂ : StrictAnti s₂) (h0₁ : s₁ ⟨N - 1, by omega⟩ = 0) (h0₂ : s₂ ⟨N - 1, by omega⟩ = 0) :
    ((1 : ℂ) / ((N.factorial : ℂ) * (2 * Real.pi : ℂ) ^ (N - 1))) *
        torusIntegral (N - 1) (fun θ => suNWeylAlt N s₁ θ * star (suNWeylAlt N s₂ θ)) = if s₁ = s₂ then 1 else 0 := by
  have hcard : (Fintype.card (suNCompactWeylData N hN).W : ℂ) = (N.factorial : ℂ) := by
    change (Fintype.card (Equiv.Perm (Fin N)) : ℂ) = _; rw [Fintype.card_perm, Fintype.card_fin]
  simp_rw [suNWeylAlt_eq_weylAlt hN h0₁, suNWeylAlt_eq_weylAlt hN h0₂]
  rw [← hcard, compact_weylAlt_orthogonality (suNCompactWeylData N hN) (suNCompactWeylData_isStrictDom hN hs₁ h0₁) (suNCompactWeylData_isStrictDom hN hs₂ h0₂)]
  simp [show (fun j : Fin (N - 1) => (s₁ ⟨j.1, by omega⟩ : ℤ)) = (fun j => (s₂ ⟨j.1, by omega⟩ : ℤ)) ↔ s₁ = s₂ from
    ⟨fun h => funext fun i => by by_cases hi : i.1 < N - 1; { exact Int.ofNat.inj (congrFun h ⟨i.1, hi⟩) }; { rw [show i = ⟨N - 1, by omega⟩ from Fin.ext (by dsimp; omega), h0₁, h0₂] }, fun h => by subst h; rfl⟩]

/-- Normalized `(N - 1)`-dimensional Weyl-measure inner product on `T^{N-1} ⊂ SU(N)`. -/
def suNWeylInner (N : ℕ) (f g : (Fin (N - 1) → ℝ) → ℂ) : ℂ :=
  ((1 : ℂ) / ((N.factorial : ℂ) * (2 * Real.pi : ℂ) ^ (N - 1))) * torusIntegral (N - 1) (fun θ => f θ * star (g θ) * ((‖suNWeylDenom N θ‖ ^ 2 : ℝ) : ℂ))
theorem suN_weylInner_of_weylAlt {N : ℕ} (hN : 1 ≤ N) {f g : (Fin (N - 1) → ℝ) → ℂ} {s₁ s₂ : Fin N → ℕ}
    (hs₁ : StrictAnti s₁) (hs₂ : StrictAnti s₂) (h0₁ : s₁ ⟨N - 1, by omega⟩ = 0) (h0₂ : s₂ ⟨N - 1, by omega⟩ = 0)
    (hf : ∀ θ, suNWeylDenom N θ * f θ = suNWeylAlt N s₁ θ) (hg : ∀ θ, suNWeylDenom N θ * g θ = suNWeylAlt N s₂ θ) :
    suNWeylInner N f g = if s₁ = s₂ then 1 else 0 := by
  have heq : (fun θ => f θ * star (g θ) * ((‖suNWeylDenom N θ‖ ^ 2 : ℝ) : ℂ)) = (fun θ => suNWeylAlt N s₁ θ * star (suNWeylAlt N s₂ θ)) := funext fun θ => by
    rw [show ((‖suNWeylDenom N θ‖ ^ 2 : ℝ) : ℂ) = suNWeylDenom N θ * star (suNWeylDenom N θ) by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow], ← hf θ, ← hg θ, star_mul']; ring
  rw [suNWeylInner, heq]; exact suN_weylAlt_orthogonality hN hs₁ hs₂ h0₁ h0₂

/-! ### 4. All-Rank `ℤ_N` Center `N`-ality, Fundamental Pieri Rule, and Concrete `CompactSU N` Bridges -/

/-- **All-Rank `ℤ_N` Center Shift & `N`-ality (`PSU(N)` descent iff `N ∣ ∑ (s_i - ρ_i)`).** -/
theorem suNWeylAlt_center_shift {N : ℕ} (hN : 1 ≤ N) (s : Fin N → ℕ) (θ : Fin (N - 1) → ℝ) :
    suNWeylAlt N s (θ + fun _ => 2 * Real.pi / (N : ℝ)) = (suNZeta N) ^ (∑ i : Fin N, s i) * suNWeylAlt N s θ := by
  have hdiag (i : Fin N) : suNTorusDiag N (θ + fun _ => 2 * Real.pi / (N : ℝ)) i = suNZeta N * suNTorusDiag N θ i := by
    rw [suNTorusDiag, suNAngle_add, eI_add, ← suNTorusDiag, ← suNTorusDiag, suNTorusDiag_centerZeta hN, mul_comm]
  rw [suNWeylAlt_eq_det, suNWeylAlt_eq_det, suNAltMat_det, suNAltMat_det, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod : ∏ i : Fin N, (suNZeta N * suNTorusDiag N θ i) ^ s (σ i) = (suNZeta N) ^ (∑ i : Fin N, s i) * ∏ i : Fin N, suNTorusDiag N θ i ^ s (σ i) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Equiv.sum_comp σ s]
  simp_rw [hdiag]; rw [hprod]; ring
theorem suNWeylChar_center_nality {N : ℕ} (hN : 1 ≤ N) {s : Fin N → ℕ} (hs : ∀ i : Fin N, suNRho N i ≤ s i) (θ : Fin (N - 1) → ℝ) :
    suNWeylAlt N s (θ + fun _ => 2 * Real.pi / (N : ℝ)) * suNWeylDenom N θ =
      Complex.exp (((∑ i : Fin N, (s i - suNRho N i) : ℕ) : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) *
        (suNWeylAlt N s θ * suNWeylDenom N (θ + fun _ => 2 * Real.pi / (N : ℝ))) := by
  have hsum : ∑ i : Fin N, s i = (∑ i : Fin N, (s i - suNRho N i)) + ∑ i : Fin N, suNRho N i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (Nat.sub_add_cancel (hs i)).symm
  simp only [suNWeylDenom]
  rw [suNWeylAlt_center_shift hN s θ, suNWeylAlt_center_shift hN (suNRho N) θ, hsum, pow_add, suNZeta, ← Complex.exp_nat_mul,
    show ((∑ i : Fin N, (s i - suNRho N i) : ℕ) : ℂ) * (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((∑ i : Fin N, (s i - suNRho N i) : ℕ) : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I by ring]; ring
theorem suN_concrete_center_action {N : ℕ} (hN : 1 ≤ N) :
    suFundGroupRep N (suNCenterZeta N) = suNZeta N • LinearMap.id ∧ suAntifundGroupRep N (suNCenterZeta N) = star (suNZeta N) • LinearMap.id ∧
    suAntisym2GroupRep N (suNCenterZeta N) = (suNZeta N ^ 2) • LinearMap.id ∧ suSym2GroupRep N (suNCenterZeta N) = (suNZeta N ^ 2) • LinearMap.id ∧
    suAdjGroupRep N (suNCenterZeta N) = LinearMap.id := by
  have hval := suNCenterZeta_val hN
  have hst : (suNZeta N • (1 : Matrix (Fin N) (Fin N) ℂ)).map star = star (suNZeta N) • (1 : Matrix (Fin N) (Fin N) ℂ) := by ext i j; by_cases hij : i = j <;> simp [hij]
  have hnorm : suNZeta N * star (suNZeta N) = 1 := by simpa [suNTorusDiag_centerZeta hN ⟨0, by omega⟩] using suNTorusDiag_mul_star N (fun _ => 2 * Real.pi / (N : ℝ)) ⟨0, by omega⟩
  exact ⟨LinearMap.ext fun v => by change (suNCenterZeta N).1 *ᵥ v = _; rw [hval, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl,
    LinearMap.ext fun v => by change ((suNCenterZeta N).1.map star) *ᵥ v = _; rw [hval, hst, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl,
    LinearMap.ext fun X => Subtype.ext <| by change (suNCenterZeta N).1 * X.1 * (suNCenterZeta N).1ᵀ = _; rw [hval]; simp [smul_smul, sq],
    LinearMap.ext fun X => Subtype.ext <| by change (suNCenterZeta N).1 * X.1 * (suNCenterZeta N).1ᵀ = _; rw [hval]; simp [smul_smul, sq],
    LinearMap.ext fun X => Subtype.ext <| by
      change (suNCenterZeta N).1 * X.1 * star (suNCenterZeta N).1 = X.1
      rw [hval, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
        show star (suNZeta N) * suNZeta N = 1 by rw [mul_comm]; exact hnorm, one_smul]⟩

private lemma suNAltMat_det_mul_step (N : ℕ) (s t : Fin N → ℕ) (x w : Fin N → ℂ) (hstep : ∀ i k : Fin N, x i ^ s k * w i = x i ^ t k) :
    (suNAltMat N s x).det * (∑ i : Fin N, w i) = ∑ k : Fin N, (suNAltMat N (Function.update s k (t k)) x).det := by
  simp_rw [suNAltMat_det]; rw [Finset.sum_mul, Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_assoc, Finset.mul_sum, ← Fintype.sum_equiv σ.symm _ _ fun _ => rfl, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun i => x i ^ s (σ i)) (Finset.mem_univ (σ.symm k)),
    ← Finset.mul_prod_erase Finset.univ (fun i => x i ^ Function.update s k (t k) (σ i)) (Finset.mem_univ (σ.symm k))]
  have hprod : ∏ i ∈ Finset.univ.erase (σ.symm k), x i ^ s (σ i) = ∏ i ∈ Finset.univ.erase (σ.symm k), x i ^ Function.update s k (t k) (σ i) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne fun heq => (Finset.mem_erase.mp hi).1 (by rw [← heq, Equiv.symm_apply_apply])]
  rw [Equiv.apply_symm_apply, Function.update_self, hprod]
  linear_combination (∏ i ∈ Finset.univ.erase (σ.symm k), x i ^ Function.update s k (t k) (σ i)) * hstep (σ.symm k) k

/-- **All-Rank Fundamental Pieri Rule for `SU(N)`** with antisymmetry collision vanishing. -/
theorem suN_fund_pieri_weylAlt (N : ℕ) (s : Fin N → ℕ) (θ : Fin (N - 1) → ℝ) :
    suNWeylAlt N s θ * (∑ i : Fin N, suNTorusDiag N θ i) = ∑ k : Fin N, suNWeylAlt N (Function.update s k (s k + 1)) θ := by
  simp_rw [suNWeylAlt_eq_det]; exact suNAltMat_det_mul_step N s (fun k => s k + 1) (suNTorusDiag N θ) (suNTorusDiag N θ) fun _ _ => (pow_succ _ _).symm
theorem suNWeylAlt_eq_zero_of_eq {N : ℕ} {s : Fin N → ℕ} {j k : Fin N} (hjk : j ≠ k) (hs : s j = s k) (θ : Fin (N - 1) → ℝ) : suNWeylAlt N s θ = 0 := by
  rw [suNWeylAlt_eq_det]; exact Matrix.det_zero_of_column_eq hjk fun i => by simp [suNAltMat, hs]
theorem suNWeylAlt_update_eq_zero_of_collision {N : ℕ} {s : Fin N → ℕ} {k : Fin N} (hk : 0 < k.1)
    (hcoll : s k + 1 = s ⟨k.1 - 1, by omega⟩) (θ : Fin (N - 1) → ℝ) : suNWeylAlt N (Function.update s k (s k + 1)) θ = 0 :=
  suNWeylAlt_eq_zero_of_eq (j := ⟨k.1 - 1, by omega⟩) (k := k) (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    (by simp [Fin.ext_iff, show k.1 - 1 ≠ k.1 by omega, hcoll]) θ
private lemma suNWeylAlt_add_one (N : ℕ) (s : Fin N → ℕ) (θ : Fin (N - 1) → ℝ) : suNWeylAlt N (fun i => s i + 1) θ = suNWeylAlt N s θ := by
  let x := suNTorusDiag N θ; rw [suNWeylAlt_eq_det, suNWeylAlt_eq_det]
  have hfac : suNAltMat N (fun i => s i + 1) x = Matrix.diagonal x * suNAltMat N s x := by ext i j; simp [suNAltMat, pow_succ']
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, suNTorusDiag_prod, one_mul]

/-- Trivial rep and shifted partitions for `N, N̄, Λ², Sym², adj` of `CompactSU N`. -/
def suNTrivRep (N : ℕ) : CompactSU N →* Module.End ℂ ℂ where toFun _ := LinearMap.id; map_one' := rfl; map_mul' _ _ := rfl
def suNFundShift (N : ℕ) : Fin N → ℕ := fun i => if i.1 = 0 then N else N - 1 - i.1
def suNAntifundShift (N : ℕ) : Fin N → ℕ := fun i => if i.1 < N - 1 then N - i.1 else 0
def suNAntisym2Shift (N : ℕ) : Fin N → ℕ := fun i => if i.1 = 0 then N else if i.1 = 1 then N - 1 else N - 1 - i.1
def suNSym2Shift (N : ℕ) : Fin N → ℕ := fun i => if i.1 = 0 then N + 1 else N - 1 - i.1
def suNAdjShift (N : ℕ) : Fin N → ℕ := fun i => if i.1 = 0 then N + 1 else if i.1 < N - 1 then N - i.1 else 0

private lemma suN_traces (N : ℕ) (θ : Fin (N - 1) → ℝ) :
    let x := suNTorusDiag N θ
    (suNTorus N θ).1.trace = ∑ i : Fin N, x i ∧ star (suNTorus N θ).1.trace = ∑ i : Fin N, (x i)⁻¹ ∧
    ((suNTorus N θ).1 * (suNTorus N θ).1).trace = ∑ i : Fin N, x i ^ 2 := by
  let x := suNTorusDiag N θ; have htr : (suNTorus N θ).1.trace = ∑ i : Fin N, x i := by simp [suNTorus, Matrix.trace, x]
  have hxne (i : Fin N) : x i ≠ 0 := Complex.exp_ne_zero _
  have hinv (i : Fin N) : star (x i) = (x i)⁻¹ := mul_left_cancel₀ (hxne i) (by rw [suNTorusDiag_mul_star, mul_inv_cancel₀ (hxne i)])
  refine ⟨htr, by rw [htr, star_sum]; exact Finset.sum_congr rfl fun i _ => hinv i, ?_⟩
  change (Matrix.diagonal x * Matrix.diagonal x).trace = _; rw [Matrix.diagonal_mul_diagonal]; simp [Matrix.trace, sq, x]

/-- **All-Rank Concrete `CompactSU N` Character Bridges (`N ≥ 3`):**
`suNWeylDenom N θ * groupChar ρ (suNTorus N θ) = suNWeylAlt N s_ρ θ` for `1, N, N̄, Λ², Sym², adj`. -/
theorem suN_concrete_groupChar_weylAlt {N : ℕ} (hN : 3 ≤ N) (θ : Fin (N - 1) → ℝ) :
    suNWeylDenom N θ * groupChar (suNTrivRep N) (suNTorus N θ) = suNWeylAlt N (suNRho N) θ ∧
    suNWeylDenom N θ * groupChar (suFundGroupRep N) (suNTorus N θ) = suNWeylAlt N (suNFundShift N) θ ∧
    suNWeylDenom N θ * groupChar (suAntifundGroupRep N) (suNTorus N θ) = suNWeylAlt N (suNAntifundShift N) θ ∧
    suNWeylDenom N θ * groupChar (suAntisym2GroupRep N) (suNTorus N θ) = suNWeylAlt N (suNAntisym2Shift N) θ ∧
    suNWeylDenom N θ * groupChar (suSym2GroupRep N) (suNTorus N θ) = suNWeylAlt N (suNSym2Shift N) θ ∧
    suNWeylDenom N θ * groupChar (suAdjGroupRep N) (suNTorus N θ) = suNWeylAlt N (suNAdjShift N) θ := by
  let x := suNTorusDiag N θ; have ht := suN_traces N θ
  let f0 : Fin N := ⟨0, by omega⟩; let f1 : Fin N := ⟨1, by omega⟩; let fL : Fin N := ⟨N - 1, by omega⟩
  have htriv : suNWeylDenom N θ * groupChar (suNTrivRep N) (suNTorus N θ) = suNWeylAlt N (suNRho N) θ := by simp [groupChar, suNTrivRep, suNWeylDenom]
  have hfund : suNWeylDenom N θ * groupChar (suFundGroupRep N) (suNTorus N θ) = suNWeylAlt N (suNFundShift N) θ := by
    rw [char_suFundGroupRep, ht.1, suNWeylDenom, suN_fund_pieri_weylAlt, Finset.sum_eq_single f0]
    · congr 1; ext i; simp [Function.update_apply, Fin.ext_iff, suNRho, suNFundShift, f0]; split_ifs <;> omega
    · intro k _ hk; have hk0 : 0 < k.1 := Nat.pos_of_ne_zero fun h => hk (Fin.ext (by simpa [f0] using h))
      exact suNWeylAlt_update_eq_zero_of_collision hk0 (by simp [suNRho]; omega) θ
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hantifund : suNWeylDenom N θ * groupChar (suAntifundGroupRep N) (suNTorus N θ) = suNWeylAlt N (suNAntifundShift N) θ := by
    rw [char_suAntifundGroupRep, ht.2.1, suNWeylDenom, ← suNWeylAlt_add_one N (suNRho N) θ, suNWeylAlt_eq_det,
      suNAltMat_det_mul_step N (fun i => suNRho N i + 1) (suNRho N) (suNTorusDiag N θ) (fun i => (suNTorusDiag N θ i)⁻¹)
        (fun i k => by rw [pow_succ, mul_assoc, mul_inv_cancel₀ (show suNTorusDiag N θ i ≠ 0 from Complex.exp_ne_zero _), mul_one])]
    simp_rw [← suNWeylAlt_eq_det]; rw [Finset.sum_eq_single fL]
    · congr 1; ext i; simp [Function.update_apply, Fin.ext_iff, suNRho, suNAntifundShift, fL]; split_ifs <;> omega
    · intro k _ hk; have hklt : k.1 < N - 1 := by have : k.1 ≠ N - 1 := fun h => hk (Fin.ext (by simpa [fL] using h)); omega
      exact suNWeylAlt_eq_zero_of_eq (j := ⟨k.1 + 1, by omega⟩) (k := k) (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (by simp [Fin.ext_iff, suNRho]; omega) θ
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsq : suNWeylDenom N θ * (∑ i : Fin N, x i) ^ 2 = suNWeylAlt N (suNSym2Shift N) θ + suNWeylAlt N (suNAntisym2Shift N) θ := by
    rw [sq, ← mul_assoc, show suNWeylDenom N θ * (∑ i : Fin N, x i) = suNWeylAlt N (suNFundShift N) θ by simpa [char_suFundGroupRep, ht.1] using hfund,
      suN_fund_pieri_weylAlt, ← Finset.sum_subset (Finset.subset_univ ({f0, f1} : Finset (Fin N))) (fun k _ hnot => by
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or, f0, f1] at hnot
          exact suNWeylAlt_update_eq_zero_of_collision (by omega) (by simp [suNFundShift, hnot.1, show k.1 - 1 ≠ 0 by omega]; omega) θ),
      Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [f0, f1] at this)]
    congr 1
    · congr 1; ext i; simp [Function.update_apply, Fin.ext_iff, suNFundShift, suNSym2Shift, f0]; split_ifs <;> omega
    · congr 1; ext i; simp [Function.update_apply, Fin.ext_iff, suNFundShift, suNAntisym2Shift, f1]; split_ifs <;> omega
  have hpow2 : suNWeylDenom N θ * (∑ i : Fin N, x i ^ 2) = suNWeylAlt N (suNSym2Shift N) θ - suNWeylAlt N (suNAntisym2Shift N) θ := by
    rw [suNWeylDenom, suNWeylAlt_eq_det, suNAltMat_det_mul_step N (suNRho N) (fun k => suNRho N k + 2) (suNTorusDiag N θ) (fun i => suNTorusDiag N θ i ^ 2)
      (fun _ _ => (pow_add _ _ _).symm)]; simp_rw [← suNWeylAlt_eq_det]
    rw [← Finset.sum_subset (Finset.subset_univ ({f0, f1} : Finset (Fin N))) (fun k _ hnot => by
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or, f0, f1] at hnot
          exact suNWeylAlt_eq_zero_of_eq (j := ⟨k.1 - 2, by omega⟩) (k := k) (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
            (by simp [Fin.ext_iff, suNRho, show k.1 - 2 ≠ k.1 by omega]; omega) θ),
      Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [f0, f1] at this)]
    have h0 : suNWeylAlt N (Function.update (suNRho N) f0 (suNRho N f0 + 2)) θ = suNWeylAlt N (suNSym2Shift N) θ := by
      congr 1; ext i; simp [Function.update_apply, Fin.ext_iff, suNRho, suNSym2Shift, f0]; split_ifs <;> omega
    have h1 : suNWeylAlt N (Function.update (suNRho N) f1 (suNRho N f1 + 2)) θ = -suNWeylAlt N (suNAntisym2Shift N) θ := by
      let sw : Equiv.Perm (Fin N) := Equiv.swap f0 f1
      have hsw_ne : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; simp [f0, f1] at this
      have hmat : suNAltMat N (Function.update (suNRho N) f1 (suNRho N f1 + 2)) x = (suNAltMat N (suNAntisym2Shift N) x).submatrix id sw := by
        ext i j; simp only [Matrix.submatrix_apply, id_eq, suNAltMat, Matrix.of_apply]; congr 1
        simp only [sw, Equiv.swap_apply_def, Function.update_apply, suNRho, suNAntisym2Shift]
        split_ifs <;> (simp_all [Fin.ext_iff, f0, f1]; try omega)
      rw [suNWeylAlt_eq_det, suNWeylAlt_eq_det, hmat, Matrix.det_permute' sw]; simp [sw, Equiv.Perm.sign_swap hsw_ne, x]
    rw [h0, h1, sub_eq_add_neg]
  have hantisym2 : suNWeylDenom N θ * groupChar (suAntisym2GroupRep N) (suNTorus N θ) = suNWeylAlt N (suNAntisym2Shift N) θ := by
    rw [char_suAntisym2GroupRep, ht.1, ht.2.2]; linear_combination (hsq - hpow2) / 2
  have hsym2 : suNWeylDenom N θ * groupChar (suSym2GroupRep N) (suNTorus N θ) = suNWeylAlt N (suNSym2Shift N) θ := by
    rw [char_suSym2GroupRep, ht.1, ht.2.2]; linear_combination (hsq + hpow2) / 2
  have hadj : suNWeylDenom N θ * groupChar (suAdjGroupRep N) (suNTorus N θ) = suNWeylAlt N (suNAdjShift N) θ := by
    have hcg := congrArg (suNWeylDenom N θ * ·) (char_suFund_mul_antifund (by omega : N ≠ 0) (suNTorus N θ))
    have hmul : suNWeylDenom N θ * (groupChar (suFundGroupRep N) (suNTorus N θ) * groupChar (suAntifundGroupRep N) (suNTorus N θ)) =
        suNWeylAlt N (suNAdjShift N) θ + suNWeylDenom N θ := by
      rw [mul_comm (groupChar (suFundGroupRep N) _), ← mul_assoc, hantifund, char_suFundGroupRep, ht.1, suN_fund_pieri_weylAlt,
        ← Finset.sum_subset (Finset.subset_univ ({f0, fL} : Finset (Fin N))) (fun k _ hnot => by
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or, f0, fL] at hnot
            exact suNWeylAlt_update_eq_zero_of_collision (by omega)
              (by simp [suNAntifundShift, show k.1 < N - 1 by omega, show k.1 - 1 < N - 1 by omega]; omega) θ),
        Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [f0, fL] at this; omega)]
      congr 1
      · congr 1; ext i; simp [Function.update_apply, Fin.ext_iff, suNAntifundShift, suNAdjShift, f0]; split_ifs <;> omega
      · rw [suNWeylDenom, ← suNWeylAlt_add_one N (suNRho N) θ]
        congr 1; ext i; simp [Function.update_apply, Fin.ext_iff, suNAntifundShift, suNRho, fL]; split_ifs <;> omega
    rw [hmul, mul_add, mul_one] at hcg; linear_combination -hcg
  exact ⟨htriv, hfund, hantifund, hantisym2, hsym2, hadj⟩

/-- Concrete `CompactSU N` group characters `(1, N, N̄, Λ², Sym², adj)` and their shifted partitions. -/
def suNConcreteGroupChar (N : ℕ) (idx : Fin 6) : CompactSU N → ℂ :=
  match idx.1 with
  | 0 => groupChar (suNTrivRep N) | 1 => groupChar (suFundGroupRep N) | 2 => groupChar (suAntifundGroupRep N)
  | 3 => groupChar (suAntisym2GroupRep N) | 4 => groupChar (suSym2GroupRep N) | _ => groupChar (suAdjGroupRep N)
def suNConcreteShift (N : ℕ) (idx : Fin 6) : Fin N → ℕ :=
  match idx.1 with
  | 0 => suNRho N | 1 => suNFundShift N | 2 => suNAntifundShift N
  | 3 => suNAntisym2Shift N | 4 => suNSym2Shift N | _ => suNAdjShift N

private lemma suNConcreteShift_valid {N : ℕ} (hN : 3 ≤ N) (idx : Fin 6) :
    StrictAnti (suNConcreteShift N idx) ∧ suNConcreteShift N idx ⟨N - 1, by omega⟩ = 0 := by
  fin_cases idx <;>
    exact ⟨fun i j hij => by simp only [suNConcreteShift, suNRho, suNFundShift, suNAntifundShift, suNAntisym2Shift, suNSym2Shift, suNAdjShift]; (try split_ifs) <;> omega,
      by simp only [suNConcreteShift, suNRho, suNFundShift, suNAntifundShift, suNAntisym2Shift, suNSym2Shift, suNAdjShift]; (try split_ifs) <;> omega⟩

/-- **All-Rank Concrete `CompactSU N` Weyl-Measure Inner Products (`N ≥ 3`) and Orthonormality (`N ≥ 4`).** -/
theorem suN_concrete_groupChar_weylInner {N : ℕ} (hN : 3 ≤ N) (i j : Fin 6) :
    suNWeylInner N (fun θ => suNConcreteGroupChar N i (suNTorus N θ)) (fun θ => suNConcreteGroupChar N j (suNTorus N θ)) =
      if suNConcreteShift N i = suNConcreteShift N j then 1 else 0 := by
  have hbridge (k : Fin 6) (θ : Fin (N - 1) → ℝ) : suNWeylDenom N θ * suNConcreteGroupChar N k (suNTorus N θ) = suNWeylAlt N (suNConcreteShift N k) θ := by
    have h := suN_concrete_groupChar_weylAlt hN θ
    fin_cases k
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2
  exact suN_weylInner_of_weylAlt (by omega) (suNConcreteShift_valid hN i).1 (suNConcreteShift_valid hN j).1
    (suNConcreteShift_valid hN i).2 (suNConcreteShift_valid hN j).2 (hbridge i) (hbridge j)

private lemma suNConcreteShift_tuple {N : ℕ} (hN : 3 ≤ N) (idx : Fin 6) :
    (suNConcreteShift N idx ⟨0, by omega⟩, suNConcreteShift N idx ⟨1, by omega⟩) =
      match idx.1 with
      | 0 => (N - 1, N - 2) | 1 => (N, N - 2) | 2 => (N, N - 1)
      | 3 => (N, N - 1) | 4 => (N + 1, N - 2) | _ => (N + 1, N - 1) := by
  fin_cases idx <;> (simp [suNConcreteShift, suNRho, suNFundShift, suNAntifundShift, suNAntisym2Shift, suNSym2Shift, suNAdjShift,
    show 0 < N - 1 by omega, show 1 < N - 1 by omega]; try omega)

theorem suN_concrete_groupChar_orthonormal {N : ℕ} (hN : 4 ≤ N) (i j : Fin 6) :
    suNWeylInner N (fun θ => suNConcreteGroupChar N i (suNTorus N θ)) (fun θ => suNConcreteGroupChar N j (suNTorus N θ)) = if i = j then 1 else 0 := by
  rw [suN_concrete_groupChar_weylInner (by omega)]
  have hinj : Function.Injective (suNConcreteShift N) := fun a b hab => by
    have ht : (suNConcreteShift N a ⟨0, by omega⟩, suNConcreteShift N a ⟨1, by omega⟩) = (suNConcreteShift N b ⟨0, by omega⟩, suNConcreteShift N b ⟨1, by omega⟩) := by rw [hab]
    rw [suNConcreteShift_tuple (by omega) a, suNConcreteShift_tuple (by omega) b] at ht
    have h2 : suNConcreteShift N a ⟨2, by omega⟩ = suNConcreteShift N b ⟨2, by omega⟩ := congrFun hab ⟨2, by omega⟩
    fin_cases a <;> fin_cases b <;> first | rfl | (simp [suNConcreteShift, suNAntifundShift, suNAntisym2Shift, show 2 < N - 1 by omega] at ht h2; try omega)
  simp [hinj.eq_iff]
theorem suN_concrete_five_orthonormal {N : ℕ} (hN : 3 ≤ N) (i j : Fin 6) (hi : i ≠ 3) (hj : j ≠ 3) :
    suNWeylInner N (fun θ => suNConcreteGroupChar N i (suNTorus N θ)) (fun θ => suNConcreteGroupChar N j (suNTorus N θ)) = if i = j then 1 else 0 := by
  rw [suN_concrete_groupChar_weylInner hN]
  have hiff : suNConcreteShift N i = suNConcreteShift N j ↔ i = j := by
    refine ⟨fun hab => ?_, fun h => h ▸ rfl⟩
    have ht : (suNConcreteShift N i ⟨0, by omega⟩, suNConcreteShift N i ⟨1, by omega⟩) = (suNConcreteShift N j ⟨0, by omega⟩, suNConcreteShift N j ⟨1, by omega⟩) := by rw [hab]
    rw [suNConcreteShift_tuple hN i, suNConcreteShift_tuple hN j] at ht
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hi | exact absurd rfl hj | (simp at ht; try omega)
  simp [hiff]

/-! ### 5. Master Summary Theorem -/

/-- Master summary of general-rank compact `SU(N)` torus Fourier orthogonality, `ℤ_N` center
structure and `PSU(N)` descent, all-rank Vandermonde Weyl denominator factorization, all-rank
`(N - 1)`-dimensional Weyl-measure orthogonality, fundamental Pieri rule, and concrete `CompactSU N`
character bridges and orthonormality. -/
theorem compact_sun_general_weyl_master :
    (∀ (k : ℕ) (m : Fin k → ℤ),
      torusIntegral k (fun θ => ∏ i : Fin k, Complex.exp ((m i : ℂ) * (θ i : ℂ) * Complex.I)) = if m = 0 then (2 * Real.pi : ℂ) ^ k else 0) ∧
    (∀ (N : ℕ), 2 ≤ N → (∀ U : CompactSU N, suNCenterZeta N * U = U * suNCenterZeta N) ∧ (suNCenterZeta N) ^ N = 1 ∧ suNCenterZeta N ≠ 1) ∧
    (∀ (N : ℕ) (θ : Fin (N - 1) → ℝ),
      suNWeylDenom N θ = ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·), (suNTorusDiag N θ i - suNTorusDiag N θ j)) ∧
    (∀ (N : ℕ) (hN : 2 ≤ N) (s₁ s₂ : Fin N → ℕ), StrictAnti s₁ → StrictAnti s₂ →
      s₁ ⟨N - 1, by omega⟩ = 0 → s₂ ⟨N - 1, by omega⟩ = 0 →
      ((1 : ℂ) / ((N.factorial : ℂ) * (2 * Real.pi : ℂ) ^ (N - 1))) *
          torusIntegral (N - 1) (fun θ => suNWeylAlt N s₁ θ * star (suNWeylAlt N s₂ θ)) = if s₁ = s₂ then 1 else 0) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ k : ℕ, (suNZeta N) ^ k = 1 ↔ N ∣ k) ∧
    (∀ (N : ℕ) (s : Fin N → ℕ) (θ : Fin (N - 1) → ℝ),
      suNWeylAlt N s θ * (∑ i : Fin N, suNTorusDiag N θ i) = ∑ k : Fin N, suNWeylAlt N (Function.update s k (s k + 1)) θ) ∧
    (∀ (N : ℕ), 3 ≤ N → ∀ i j : Fin 6,
      suNWeylInner N (fun θ => suNConcreteGroupChar N i (suNTorus N θ)) (fun θ => suNConcreteGroupChar N j (suNTorus N θ)) =
        if suNConcreteShift N i = suNConcreteShift N j then 1 else 0) ∧
    (∀ (N : ℕ), 4 ≤ N → ∀ i j : Fin 6,
      suNWeylInner N (fun θ => suNConcreteGroupChar N i (suNTorus N θ)) (fun θ => suNConcreteGroupChar N j (suNTorus N θ)) =
        if i = j then 1 else 0) :=
  ⟨torusIntegral_fourier,
   fun _ hN => ⟨suNCenterZeta_center (by omega), suNCenterZeta_pow (by omega), suNCenterZeta_ne_one hN⟩,
   suNWeylDenom_eq_vandermonde,
   fun _ hN _ _ hs₁ hs₂ h0₁ h0₂ => suN_weylAlt_orthogonality (by omega) hs₁ hs₂ h0₁ h0₂,
   fun _ hN => suNZeta_pow_eq_one_iff hN, suN_fund_pieri_weylAlt,
   fun _ hN => suN_concrete_groupChar_weylInner hN, fun _ hN => suN_concrete_groupChar_orthonormal hN⟩

end
end EverythingIsALie.CompactLie