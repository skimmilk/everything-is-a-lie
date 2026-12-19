/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.YangMills2DYoungContentAndOmega
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.List.OfFn

/-!
# Riemann–Hurwitz Euler Characteristic and Exact Frobenius–Burnside Simple Hurwitz Numbers

Establishes the symmetric-group monodromy theory of simple branched covers of closed orientable
surfaces `Σ_g`:

1. **Riemann–Hurwitz worldsheet Euler characteristic (`worldsheetEulerChar n g b = n(2 - 2g) - b`):**
   torus specialization (`-b`), unbranched specialization (`n(2 - 2g)`), and the exact parity law
   `Even (worldsheetEulerChar n g b) ↔ Even b`.
2. **Exact Hurwitz monodromy counts on `Equiv.Perm (Fin n)`:**
   defines `hurwitzDist n g b σ`, `hurwitzCount n g b`, the automorphism-weighted simple Hurwitz
   number `hurwitzWeighted n g b = hurwitzCount n g b / n!`, and the Frobenius–Burnside spectral
   Hurwitz sum `hurwitzSpectral n g b = ∑_{R ⊢ n} (d_R / n!)^{2 - 2g} κ_R^b`, with exact handle
   (`g → g + 1`) and simple-branch-point (`b → b + 1`) convolution recurrences.
3. **Exact Frobenius–Burnside Hurwitz theorems for degrees `n = 1, 2, 3` and all `g, b : ℕ`:**
   proves `hurwitzWeighted n g b = hurwitzSpectral n g b` directly on `Equiv.Perm (Fin n)` for
   `n = 1, 2, 3` and every `g, b : ℕ`, together with Riemann–Hurwitz parity vanishing at `b = 1`.
-/

namespace EverythingIsALie.Bridge.YangMills2DGrossTaylor

open scoped BigOperators

noncomputable section

private local instance instFintypeSwap (n : ℕ) :
    Fintype { τ : Equiv.Perm (Fin n) // τ.IsSwap } := by
  classical exact inferInstance

/-! ### 1. Riemann–Hurwitz Worldsheet Euler Characteristic -/

/-- Riemann–Hurwitz worldsheet Euler characteristic `χ_ws = n (2 - 2g) - b` of a degree-`n`
branched cover of `Σ_g` with `b` simple branch points. -/
def worldsheetEulerChar (n g b : ℕ) : ℤ := (n : ℤ) * (2 - 2 * (g : ℤ)) - (b : ℤ)

lemma worldsheetEulerChar_torus (n b : ℕ) : worldsheetEulerChar n 1 b = -(b : ℤ) := by
  unfold worldsheetEulerChar; ring

lemma worldsheetEulerChar_unbranched (n g : ℕ) :
    worldsheetEulerChar n g 0 = (n : ℤ) * (2 - 2 * (g : ℤ)) := by
  unfold worldsheetEulerChar; ring

/-- Riemann–Hurwitz parity law: a closed orientable worldsheet has even Euler characteristic
if and only if the number of simple branch points `b` is even. -/
theorem worldsheetEulerChar_even_iff (n g b : ℕ) :
    Even (worldsheetEulerChar n g b) ↔ Even b := by
  unfold worldsheetEulerChar
  constructor
  · rintro ⟨k, hk⟩
    have hdvd : (2 : ℤ) ∣ (b : ℤ) := ⟨(n : ℤ) * (1 - (g : ℤ)) - k, by linarith⟩
    exact even_iff_two_dvd.mpr (Int.ofNat_dvd.mp hdvd)
  · rintro ⟨k, hk⟩
    have hb : (b : ℤ) = 2 * (k : ℤ) := by omega
    exact ⟨(n : ℤ) * (1 - (g : ℤ)) - (k : ℤ), by linarith⟩

/-! ### 2. Exact Monodromy Hurwitz Counts and Convolution Recurrences -/

/-- Ordered product of `g` handle commutators `∏_{i=0}^{g-1} [a_i, b_i]` in `S_n`. -/
def commutatorProd {n g : ℕ} (a b_h : Fin g → Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (List.ofFn (fun i : Fin g => a i * b_h i * (a i)⁻¹ * (b_h i)⁻¹)).prod

/-- Ordered product of `b` simple transpositions (swaps) in `S_n`. -/
def swapProd {n b : ℕ} (τ : Fin b → { σ : Equiv.Perm (Fin n) // σ.IsSwap }) : Equiv.Perm (Fin n) :=
  (List.ofFn (fun j : Fin b => (τ j).1)).prod

/-- Number of monodromy tuples `(a, b_h, τ)` on `Σ_g` with `b` simple branch points whose total
monodromy product equals `σ ∈ S_n`. -/
def hurwitzDist (n g b : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact Fintype.card { x : (Fin g → Equiv.Perm (Fin n)) × (Fin g → Equiv.Perm (Fin n)) ×
      (Fin b → { τ : Equiv.Perm (Fin n) // τ.IsSwap }) //
    commutatorProd x.1 x.2.1 * swapProd x.2.2 = σ }

/-- Exact Hurwitz monodromy count of degree-`n` branched covers of `Σ_g` with `b` simple branch points. -/
def hurwitzCount (n g b : ℕ) : ℕ := hurwitzDist n g b 1

/-- Automorphism-weighted simple Hurwitz number `H_{g, b}(n) = hurwitzCount n g b / n!`. -/
def hurwitzWeighted (n g b : ℕ) : ℚ := (hurwitzCount n g b : ℚ) / (n.factorial : ℚ)

/-- Frobenius–Burnside spectral Hurwitz sum `∑_{R ⊢ n} (d_R / n!)^{2 - 2g} κ_R^b`. -/
def hurwitzSpectral (n g b : ℕ) : ℚ :=
  ∑ R : YoungPart n,
    ((symRepDim R.val : ℚ) / (n.factorial : ℚ)) ^ (2 - 2 * (g : ℤ)) *
      (kappaYoung R.val : ℚ) ^ b

lemma hurwitzDist_zero_zero (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    hurwitzDist n 0 0 σ = if σ = 1 then 1 else 0 := by
  classical
  unfold hurwitzDist
  split_ifs with hσ
  · subst hσ
    have huniq : Unique { x : (Fin 0 → Equiv.Perm (Fin n)) × (Fin 0 → Equiv.Perm (Fin n)) ×
        (Fin 0 → { τ : Equiv.Perm (Fin n) // τ.IsSwap }) //
        commutatorProd x.1 x.2.1 * swapProd x.2.2 = 1 } :=
      { default := ⟨(Fin.elim0, Fin.elim0, Fin.elim0), by simp [commutatorProd, swapProd]⟩
        uniq := fun ⟨⟨_, _, _⟩, _⟩ => Subtype.ext (Prod.ext (funext fun i => Fin.elim0 i)
          (Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i))) }
    exact Fintype.card_unique
  · have hemp : IsEmpty { x : (Fin 0 → Equiv.Perm (Fin n)) × (Fin 0 → Equiv.Perm (Fin n)) ×
        (Fin 0 → { τ : Equiv.Perm (Fin n) // τ.IsSwap }) //
        commutatorProd x.1 x.2.1 * swapProd x.2.2 = σ } :=
      ⟨fun ⟨_, hx⟩ => hσ (by simpa [commutatorProd, swapProd] using hx.symm)⟩
    exact Fintype.card_eq_zero

lemma hurwitzDist_succ_b (n g b : ℕ) (σ : Equiv.Perm (Fin n)) :
    hurwitzDist n g (b + 1) σ =
      ∑ τ : { τ : Equiv.Perm (Fin n) // τ.IsSwap }, hurwitzDist n g b (σ * τ.1⁻¹) := by
  classical
  unfold hurwitzDist
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun ⟨⟨a, b_h, τ⟩, hx⟩ =>
        ⟨τ (Fin.last b), ⟨(a, b_h, fun j => τ j.castSucc), ?_⟩⟩
      invFun := fun ⟨t, ⟨⟨a, b_h, τ⟩, hx⟩⟩ =>
        ⟨(a, b_h, Fin.snoc τ t), ?_⟩
      left_inv := fun ⟨⟨a, b_h, τ⟩, _⟩ => by
        apply Subtype.ext; dsimp; congr 2; ext j
        refine Fin.lastCases ?_ ?_ j <;> simp [Fin.snoc]
      right_inv := fun ⟨t, ⟨⟨a, b_h, τ⟩, _⟩⟩ => by
        dsimp only; simp only [Fin.snoc_castSucc]
        have hsig : ∀ (t₁ t₂ : { τ : Equiv.Perm (Fin n) // τ.IsSwap }) (_ : t₁ = t₂)
            (p₁ : commutatorProd a b_h * swapProd τ = σ * t₁.1⁻¹)
            (p₂ : commutatorProd a b_h * swapProd τ = σ * t₂.1⁻¹),
            (⟨t₁, ⟨(a, b_h, τ), p₁⟩⟩ : (τ : { τ : Equiv.Perm (Fin n) // τ.IsSwap }) ×
              { x : (Fin g → Equiv.Perm (Fin n)) × (Fin g → Equiv.Perm (Fin n)) ×
                (Fin b → { τ : Equiv.Perm (Fin n) // τ.IsSwap }) //
                commutatorProd x.1 x.2.1 * swapProd x.2.2 = σ * τ.1⁻¹ }) =
            ⟨t₂, ⟨(a, b_h, τ), p₂⟩⟩ := by
          rintro _ _ rfl _ _; rfl
        exact hsig _ _ (by simp [Fin.snoc]) _ _ }
  · have hsp : swapProd τ = swapProd (fun j : Fin b => τ j.castSucc) * (τ (Fin.last b)).1 := by
      unfold swapProd; rw [List.ofFn_succ', List.prod_concat]
    rw [hsp, ← mul_assoc] at hx
    exact eq_mul_inv_of_mul_eq hx
  · have hsp : swapProd (Fin.snoc τ t) = swapProd τ * t.1 := by
      unfold swapProd; rw [List.ofFn_succ', List.prod_concat]
      simp [Fin.snoc]
    rw [hsp, ← mul_assoc, hx, inv_mul_cancel_right]

lemma hurwitzDist_succ_g (n g b : ℕ) (σ : Equiv.Perm (Fin n)) :
    hurwitzDist n (g + 1) b σ =
      ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        hurwitzDist n g b ((p.1 * p.2 * p.1⁻¹ * p.2⁻¹)⁻¹ * σ) := by
  classical
  unfold hurwitzDist
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun ⟨⟨a, b_h, τ⟩, hx⟩ =>
        ⟨(a 0, b_h 0), ⟨(fun i => a i.succ, fun i => b_h i.succ, τ), ?_⟩⟩
      invFun := fun ⟨p, ⟨⟨a, b_h, τ⟩, hx⟩⟩ =>
        ⟨(Fin.cons p.1 a, Fin.cons p.2 b_h, τ), ?_⟩
      left_inv := fun ⟨⟨a, b_h, τ⟩, _⟩ => by
        apply Subtype.ext; dsimp
        exact Prod.ext (funext fun i => Fin.cases rfl (fun _ => rfl) i)
          (Prod.ext (funext fun i => Fin.cases rfl (fun _ => rfl) i) rfl)
      right_inv := fun ⟨p, ⟨⟨a, b_h, τ⟩, _⟩⟩ => by
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        dsimp; exact Prod.ext rfl (Prod.ext rfl rfl) }
  · have hcp : commutatorProd a b_h =
        (a 0 * b_h 0 * (a 0)⁻¹ * (b_h 0)⁻¹) * commutatorProd (fun i => a i.succ) (fun i => b_h i.succ) := by
      unfold commutatorProd; rw [List.ofFn_succ, List.prod_cons]
    rw [hcp, mul_assoc] at hx
    exact eq_inv_mul_of_mul_eq hx
  · have hcp : commutatorProd (Fin.cons p.1 a) (Fin.cons p.2 b_h) =
        (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) * commutatorProd a b_h := by
      unfold commutatorProd; rw [List.ofFn_succ, List.prod_cons]; rfl
    rw [hcp, mul_assoc, hx, mul_inv_cancel_left]

/-! ### 3. Explicit Partitions and Exact Frobenius–Burnside Hurwitz Theorems for `n = 1, 2, 3` -/

/-- Unique 1-box Young diagram `(1)`. -/
def part1_1 : YoungPart 1 where
  val := ![1]
  antitone := fun i j _ => by fin_cases i; fin_cases j; rfl
  sum_eq := by decide

lemma univ_youngPart_1 : (Finset.univ : Finset (YoungPart 1)) = {part1_1} := by
  ext R; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  ext i; fin_cases i; simpa [part1_1] using R.sum_eq

lemma symRepDim_part1_1 : symRepDim part1_1.val = 1 := by decide
lemma kappaYoung_part1_1 : kappaYoung part1_1.val = 0 := by decide

lemma hurwitzSpectral_n1 (g b : ℕ) : hurwitzSpectral 1 g b = (0 : ℚ) ^ b := by
  unfold hurwitzSpectral
  rw [univ_youngPart_1, Finset.sum_singleton, symRepDim_part1_1, kappaYoung_part1_1]
  norm_num

/-- **Exact Frobenius–Burnside Hurwitz theorem for degree `n = 1`:**
`hurwitzWeighted 1 g b = hurwitzSpectral 1 g b` for all `g, b : ℕ`. -/
theorem hurwitzWeighted_eq_spectral_n1 (g b : ℕ) :
    hurwitzWeighted 1 g b = hurwitzSpectral 1 g b := by
  rw [hurwitzSpectral_n1]
  unfold hurwitzWeighted hurwitzCount
  cases b with
  | zero =>
    have h1 : ∀ m : ℕ, hurwitzDist 1 m 0 1 = 1 := by
      intro m; induction m with
      | zero => simp [hurwitzDist_zero_zero]
      | succ m ih =>
        rw [hurwitzDist_succ_g]
        let _ : Unique (Equiv.Perm (Fin 1) × Equiv.Perm (Fin 1)) :=
          ⟨⟨(1, 1)⟩, fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
        rw [Fintype.sum_unique]
        have h1eq : ((default : Equiv.Perm (Fin 1) × Equiv.Perm (Fin 1)).1 *
            (default : Equiv.Perm (Fin 1) × Equiv.Perm (Fin 1)).2 *
            (default : Equiv.Perm (Fin 1) × Equiv.Perm (Fin 1)).1⁻¹ *
            (default : Equiv.Perm (Fin 1) × Equiv.Perm (Fin 1)).2⁻¹)⁻¹ * 1 = 1 :=
          Subsingleton.elim _ _
        rw [h1eq, ih]
    rw [h1 g]; norm_num
  | succ b =>
    rw [hurwitzDist_succ_b]
    have hemp : IsEmpty { τ : Equiv.Perm (Fin 1) // τ.IsSwap } :=
      ⟨fun ⟨_, x, y, hxy, _⟩ => hxy (Subsingleton.elim x y)⟩
    rw [Fintype.sum_empty]; simp

/-- Symmetric 2-box Young diagram `(2, 0)`. -/
def part2_2 : YoungPart 2 where
  val := ![2, 0]
  antitone := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
  sum_eq := by decide

/-- Antisymmetric 2-box Young diagram `(1, 1)`. -/
def part2_11 : YoungPart 2 where
  val := ![1, 1]
  antitone := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
  sum_eq := by decide

lemma part2_ne : part2_2 ≠ part2_11 := fun h => by
  have := congrFun (congrArg YoungPart.val h) 0; simp [part2_2, part2_11] at this

lemma univ_youngPart_2 : (Finset.univ : Finset (YoungPart 2)) = {part2_2, part2_11} := by
  ext R; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hsum : R.val 0 + R.val 1 = 2 := by simpa [Fin.sum_univ_two] using R.sum_eq
  have hge : R.val 1 ≤ R.val 0 := R.antitone (by decide : (0 : Fin 2) ≤ 1)
  have hcases : (R.val 0 = 2 ∧ R.val 1 = 0) ∨ (R.val 0 = 1 ∧ R.val 1 = 1) := by omega
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; ext i; fin_cases i <;> simp [part2_2, h0, h1]
  · right; ext i; fin_cases i <;> simp [part2_11, h0, h1]

lemma symRepDim_part2_2 : symRepDim part2_2.val = 1 := by decide
lemma symRepDim_part2_11 : symRepDim part2_11.val = 1 := by decide
lemma kappaYoung_part2_2 : kappaYoung part2_2.val = 1 := by decide
lemma kappaYoung_part2_11 : kappaYoung part2_11.val = -1 := by decide

lemma hurwitzSpectral_n2 (g b : ℕ) :
    hurwitzSpectral 2 g b = (1 / 2 : ℚ) ^ (2 - 2 * (g : ℤ)) * (1 + (-1 : ℚ) ^ b) := by
  unfold hurwitzSpectral
  rw [univ_youngPart_2, Finset.sum_pair part2_ne, symRepDim_part2_2, symRepDim_part2_11,
    kappaYoung_part2_2, kappaYoung_part2_11]
  norm_num; ring

/-- **Exact Frobenius–Burnside Hurwitz theorem for degree `n = 2`:**
`hurwitzWeighted 2 g b = hurwitzSpectral 2 g b` for all `g, b : ℕ`. -/
theorem hurwitzWeighted_eq_spectral_n2 (g b : ℕ) :
    hurwitzWeighted 2 g b = hurwitzSpectral 2 g b := by
  let s₂ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hs₂_ne : s₂ ≠ 1 := fun h => by have := Equiv.congr_fun h 0; simp [s₂] at this
  have hs₂_swap : s₂.IsSwap := ⟨0, 1, by decide, rfl⟩
  have hperm2 : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = s₂ := fun σ => by
    generalize h0 : σ 0 = v0; generalize h1 : σ 1 = v1
    fin_cases v0 <;> fin_cases v1
    · exfalso; exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; ext i; fin_cases i <;> simp [s₂, h0, h1]
    · exfalso; exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  let _ : Unique { τ : Equiv.Perm (Fin 2) // τ.IsSwap } :=
    { default := ⟨s₂, hs₂_swap⟩
      uniq := fun ⟨τ, hτ⟩ => Subtype.ext (by
        rcases hperm2 τ with rfl | rfl
        · exfalso; rcases hτ with ⟨x, y, hxy, hEq⟩
          have := Equiv.congr_fun hEq x; simp at this; exact hxy this
        · rfl) }
  have hcomm2 : ∀ a b_h : Equiv.Perm (Fin 2), a * b_h * a⁻¹ * b_h⁻¹ = 1 := fun a b_h => by
    rcases hperm2 a with rfl | rfl <;> rcases hperm2 b_h with rfl | rfl <;>
      (ext i; fin_cases i <;> decide)
  have hdist2 : ∀ g b (σ : Equiv.Perm (Fin 2)),
      (hurwitzDist 2 g b σ : ℚ) =
        (4 : ℚ) ^ g * (if σ = 1 then (1 + (-1 : ℚ) ^ b) / 2 else (1 - (-1 : ℚ) ^ b) / 2) := by
    intro g; induction g with
    | zero =>
      intro b; induction b with
      | zero => intro σ; rw [hurwitzDist_zero_zero]; split_ifs <;> norm_num
      | succ b ih =>
        intro σ
        rw [hurwitzDist_succ_b, Fintype.sum_unique]
        change (hurwitzDist 2 0 b (σ * s₂⁻¹) : ℚ) = _
        rw [ih]
        rcases hperm2 σ with rfl | rfl
        · have hne : (1 : Equiv.Perm (Fin 2)) * s₂⁻¹ ≠ 1 := by simp [s₂, hs₂_ne]
          rw [if_neg hne, if_pos rfl, pow_succ]; ring
        · rw [if_pos (mul_inv_cancel s₂), if_neg hs₂_ne, pow_succ]; ring
    | succ g ih =>
      intro b σ; rw [hurwitzDist_succ_g]
      have hconst : ∀ p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2),
          hurwitzDist 2 g b ((p.1 * p.2 * p.1⁻¹ * p.2⁻¹)⁻¹ * σ) = hurwitzDist 2 g b σ := fun p => by
        rw [hcomm2 p.1 p.2]; simp
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
      push_cast; rw [ih b σ, pow_succ]; norm_num; split_ifs <;> ring
  rw [hurwitzSpectral_n2]; unfold hurwitzWeighted hurwitzCount
  rw [hdist2 g b 1, if_pos rfl]
  have hpow : (1 / 2 : ℚ) ^ (2 - 2 * (g : ℤ)) = (4 : ℚ) ^ g / 4 := by
    rw [show (2 - 2 * (g : ℤ) : ℤ) = (2 : ℤ) - ((2 * g : ℕ) : ℤ) by push_cast; ring,
      zpow_sub₀ (by norm_num : (1 / 2 : ℚ) ≠ 0), zpow_natCast, pow_mul]
    norm_num; field_simp; rw [← mul_pow]; norm_num
  rw [hpow]; norm_num; ring

/-- The three 3-box Young diagrams `(3,0,0)`, `(2,1,0)`, and `(1,1,1)`. -/
def part3_3 : YoungPart 3 where
  val := ![3, 0, 0]
  antitone := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
  sum_eq := by decide

def part3_21 : YoungPart 3 where
  val := ![2, 1, 0]
  antitone := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
  sum_eq := by decide

def part3_111 : YoungPart 3 where
  val := ![1, 1, 1]
  antitone := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
  sum_eq := by decide

lemma univ_youngPart_3 :
    (Finset.univ : Finset (YoungPart 3)) = {part3_3, part3_21, part3_111} := by
  ext R; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hsum : R.val 0 + R.val 1 + R.val 2 = 3 := by
    have := R.sum_eq; rw [Fin.sum_univ_three] at this; exact this
  have h01 : R.val 1 ≤ R.val 0 := R.antitone (by decide : (0 : Fin 3) ≤ 1)
  have h12 : R.val 2 ≤ R.val 1 := R.antitone (by decide : (1 : Fin 3) ≤ 2)
  have hcases : (R.val 0 = 3 ∧ R.val 1 = 0 ∧ R.val 2 = 0) ∨
      (R.val 0 = 2 ∧ R.val 1 = 1 ∧ R.val 2 = 0) ∨
      (R.val 0 = 1 ∧ R.val 1 = 1 ∧ R.val 2 = 1) := by omega
  rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · left; ext i; fin_cases i <;> simp [part3_3, a, b, c]
  · right; left; ext i; fin_cases i <;> simp [part3_21, a, b, c]
  · right; right; ext i; fin_cases i <;> simp [part3_111, a, b, c]

lemma symRepDim_part3_3 : symRepDim part3_3.val = 1 := by decide
lemma symRepDim_part3_21 : symRepDim part3_21.val = 2 := by decide
lemma symRepDim_part3_111 : symRepDim part3_111.val = 1 := by decide
lemma kappaYoung_part3_3 : kappaYoung part3_3.val = 3 := by decide
lemma kappaYoung_part3_21 : kappaYoung part3_21.val = 0 := by decide
lemma kappaYoung_part3_111 : kappaYoung part3_111.val = -3 := by decide

lemma hurwitzSpectral_n3 (g b : ℕ) :
    hurwitzSpectral 3 g b =
      (1 / 6 : ℚ) ^ (2 - 2 * (g : ℤ)) * (3 : ℚ) ^ b +
      (1 / 3 : ℚ) ^ (2 - 2 * (g : ℤ)) * (0 : ℚ) ^ b +
      (1 / 6 : ℚ) ^ (2 - 2 * (g : ℤ)) * (-3 : ℚ) ^ b := by
  have h12 : part3_3 ≠ part3_21 := fun h => by
    have := congrFun (congrArg YoungPart.val h) 0; simp [part3_3, part3_21] at this
  have h13 : part3_3 ≠ part3_111 := fun h => by
    have := congrFun (congrArg YoungPart.val h) 0; simp [part3_3, part3_111] at this
  have h23 : part3_21 ≠ part3_111 := fun h => by
    have := congrFun (congrArg YoungPart.val h) 0; simp [part3_21, part3_111] at this
  unfold hurwitzSpectral
  rw [univ_youngPart_3, Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_pair h23, symRepDim_part3_3, symRepDim_part3_21, symRepDim_part3_111,
    kappaYoung_part3_3, kappaYoung_part3_21, kappaYoung_part3_111]
  norm_num; ring

private abbrev s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private abbrev s02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
private abbrev s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
private abbrev cyc1 : Equiv.Perm (Fin 3) := s01 * s12
private abbrev cyc2 : Equiv.Perm (Fin 3) := s12 * s01

private lemma perm3_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = s01 ∨ σ = s02 ∨ σ = s12 ∨ σ = cyc1 ∨ σ = cyc2 := by
  generalize h0 : σ 0 = v0; generalize h1 : σ 1 = v1; generalize h2 : σ 2 = v2
  have hmk : ∀ τ : Equiv.Perm (Fin 3), τ 0 = v0 → τ 1 = v1 → τ 2 = v2 → σ = τ := fun τ t0 t1 t2 => by
    ext i; fin_cases i
    · exact congrArg Fin.val (h0.trans t0.symm)
    · exact congrArg Fin.val (h1.trans t1.symm)
    · exact congrArg Fin.val (h2.trans t2.symm)
  fin_cases v0 <;> fin_cases v1 <;> fin_cases v2
  all_goals first
    | (exfalso; exact absurd (σ.injective (h0.trans h1.symm)) (by decide))
    | (exfalso; exact absurd (σ.injective (h0.trans h2.symm)) (by decide))
    | (exfalso; exact absurd (σ.injective (h1.trans h2.symm)) (by decide))
    | exact Or.inl (hmk 1 (by decide) (by decide) (by decide))
    | exact Or.inr (Or.inl (hmk s01 (by decide) (by decide) (by decide)))
    | exact Or.inr (Or.inr (Or.inl (hmk s02 (by decide) (by decide) (by decide))))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (hmk s12 (by decide) (by decide) (by decide)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmk cyc1 (by decide) (by decide) (by decide))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hmk cyc2 (by decide) (by decide) (by decide))))))

private lemma sum_perm3_eq {α : Type*} [AddCommMonoid α] (f : Equiv.Perm (Fin 3) → α) :
    ∑ σ : Equiv.Perm (Fin 3), f σ = f 1 + f s01 + f s02 + f s12 + f cyc1 + f cyc2 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, s01, s02, s12, cyc1, cyc2} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact perm3_cases σ
  rw [huniv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  abel

private lemma sum_swaps3_eq {α : Type*} [AddCommMonoid α] (f : Equiv.Perm (Fin 3) → α) :
    ∑ τ : { τ : Equiv.Perm (Fin 3) // τ.IsSwap }, f τ.1 = f s01 + f s02 + f s12 := by
  have hswap_iff : ∀ σ : Equiv.Perm (Fin 3), σ.IsSwap ↔ σ ∈ ({s01, s02, s12} : Finset _) := fun σ => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hsw
      rcases perm3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; rcases hsw with ⟨x, y, hxy, hEq⟩
        have := Equiv.congr_fun hEq x; simp at this; exact hxy this
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exfalso; rcases hsw with ⟨x, y, _, hEq⟩
        exact absurd (by rw [hEq]; exact Equiv.swap_mul_self x y : cyc1 * cyc1 = 1) (by decide)
      · exfalso; rcases hsw with ⟨x, y, _, hEq⟩
        exact absurd (by rw [hEq]; exact Equiv.swap_mul_self x y : cyc2 * cyc2 = 1) (by decide)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, 1, by decide, rfl⟩
      · exact ⟨0, 2, by decide, rfl⟩
      · exact ⟨1, 2, by decide, rfl⟩
  let e : { τ : Equiv.Perm (Fin 3) // τ.IsSwap } ≃ { τ : Equiv.Perm (Fin 3) // τ ∈ ({s01, s02, s12} : Finset _) } :=
    Equiv.subtypeEquivRight hswap_iff
  rw [Fintype.sum_equiv e (fun τ => f τ.1) (fun τ => f τ.1) (fun _ => rfl),
    Finset.sum_coe_sort ({s01, s02, s12} : Finset _),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

private def hurwitzDist3Formula (g b : ℕ) (σ : Equiv.Perm (Fin 3)) : ℚ :=
  if σ = 1 then
    (6 : ℚ) ^ (2 * (g : ℤ) - 1) *
      ((3 : ℚ) ^ b + (-3 : ℚ) ^ b + (2 : ℚ) ^ (2 - 2 * (g : ℤ)) * (0 : ℚ) ^ b)
  else if σ = s01 ∨ σ = s02 ∨ σ = s12 then
    (6 : ℚ) ^ (2 * (g : ℤ) - 1) * ((3 : ℚ) ^ b - (-3 : ℚ) ^ b)
  else
    (6 : ℚ) ^ (2 * (g : ℤ) - 1) *
      ((3 : ℚ) ^ b + (-3 : ℚ) ^ b - (2 : ℚ) ^ (1 - 2 * (g : ℤ)) * (0 : ℚ) ^ b)

/-- **Exact Frobenius–Burnside Hurwitz theorem for degree `n = 3`:**
`hurwitzWeighted 3 g b = hurwitzSpectral 3 g b` for all `g, b : ℕ`. -/
theorem hurwitzWeighted_eq_spectral_n3 (g b : ℕ) :
    hurwitzWeighted 3 g b = hurwitzSpectral 3 g b := by
  have hcomm_sum : ∀ (F : Equiv.Perm (Fin 3) → ℚ),
      ∑ p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3), F ((p.1 * p.2 * p.1⁻¹ * p.2⁻¹)⁻¹) =
        18 * F 1 + 9 * F cyc1 + 9 * F cyc2 := fun F => by
    rw [Fintype.sum_prod_type]
    simp_rw [sum_perm3_eq]
    have e1 : ∀ a : Equiv.Perm (Fin 3), ((1 : Equiv.Perm (Fin 3)) * a * 1⁻¹ * a⁻¹)⁻¹ = 1 := fun _ => by simp
    have e2 : ∀ a : Equiv.Perm (Fin 3), (a * (1 : Equiv.Perm (Fin 3)) * a⁻¹ * 1⁻¹)⁻¹ = 1 := fun _ => by simp
    have htab :
        (s01 * s01 * s01⁻¹ * s01⁻¹)⁻¹ = (1 : Equiv.Perm (Fin 3)) ∧
        (s01 * s02 * s01⁻¹ * s02⁻¹)⁻¹ = cyc2 ∧ (s01 * s12 * s01⁻¹ * s12⁻¹)⁻¹ = cyc1 ∧
        (s01 * cyc1 * s01⁻¹ * cyc1⁻¹)⁻¹ = cyc2 ∧ (s01 * cyc2 * s01⁻¹ * cyc2⁻¹)⁻¹ = cyc1 ∧
        (s02 * s01 * s02⁻¹ * s01⁻¹)⁻¹ = cyc1 ∧ (s02 * s02 * s02⁻¹ * s02⁻¹)⁻¹ = 1 ∧
        (s02 * s12 * s02⁻¹ * s12⁻¹)⁻¹ = cyc2 ∧ (s02 * cyc1 * s02⁻¹ * cyc1⁻¹)⁻¹ = cyc2 ∧
        (s02 * cyc2 * s02⁻¹ * cyc2⁻¹)⁻¹ = cyc1 ∧ (s12 * s01 * s12⁻¹ * s01⁻¹)⁻¹ = cyc2 ∧
        (s12 * s02 * s12⁻¹ * s02⁻¹)⁻¹ = cyc1 ∧ (s12 * s12 * s12⁻¹ * s12⁻¹)⁻¹ = 1 ∧
        (s12 * cyc1 * s12⁻¹ * cyc1⁻¹)⁻¹ = cyc2 ∧ (s12 * cyc2 * s12⁻¹ * cyc2⁻¹)⁻¹ = cyc1 ∧
        (cyc1 * s01 * cyc1⁻¹ * s01⁻¹)⁻¹ = cyc1 ∧ (cyc1 * s02 * cyc1⁻¹ * s02⁻¹)⁻¹ = cyc1 ∧
        (cyc1 * s12 * cyc1⁻¹ * s12⁻¹)⁻¹ = cyc1 ∧ (cyc1 * cyc1 * cyc1⁻¹ * cyc1⁻¹)⁻¹ = 1 ∧
        (cyc1 * cyc2 * cyc1⁻¹ * cyc2⁻¹)⁻¹ = 1 ∧ (cyc2 * s01 * cyc2⁻¹ * s01⁻¹)⁻¹ = cyc2 ∧
        (cyc2 * s02 * cyc2⁻¹ * s02⁻¹)⁻¹ = cyc2 ∧ (cyc2 * s12 * cyc2⁻¹ * s12⁻¹)⁻¹ = cyc2 ∧
        (cyc2 * cyc1 * cyc2⁻¹ * cyc1⁻¹)⁻¹ = 1 ∧ (cyc2 * cyc2 * cyc2⁻¹ * cyc2⁻¹)⁻¹ = 1 := by
      decide
    simp only [e1, e2, htab]; ring
  have hdist_b0 : ∀ g (σ : Equiv.Perm (Fin 3)),
      (hurwitzDist 3 g 0 σ : ℚ) = hurwitzDist3Formula g 0 σ := by
    intro g; induction g with
    | zero =>
      intro σ; rw [hurwitzDist_zero_zero]; unfold hurwitzDist3Formula
      rcases perm3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [show ¬(s01 = 1) by decide, show ¬(s02 = 1) by decide, show ¬(s12 = 1) by decide,
          show ¬(cyc1 = 1) by decide, show ¬(cyc2 = 1) by decide,
          show ¬(cyc1 = s01 ∨ cyc1 = s02 ∨ cyc1 = s12) by decide,
          show ¬(cyc2 = s01 ∨ cyc2 = s02 ∨ cyc2 = s12) by decide,
          or_true, true_or, ↓reduceIte]; norm_num)
    | succ g ih =>
      intro σ; rw [hurwitzDist_succ_g]; push_cast; simp_rw [ih]
      rw [hcomm_sum (fun τ => hurwitzDist3Formula g 0 (τ * σ))]
      have hf1 : hurwitzDist3Formula g 0 1 =
          (6 : ℚ) ^ (2 * (g : ℤ) - 1) * (2 + (2 : ℚ) ^ (2 - 2 * (g : ℤ))) := by
        unfold hurwitzDist3Formula; simp only [↓reduceIte, pow_zero, mul_one]; ring
      have hfc : ∀ τ : Equiv.Perm (Fin 3), τ = cyc1 ∨ τ = cyc2 →
          hurwitzDist3Formula g 0 τ =
            (6 : ℚ) ^ (2 * (g : ℤ) - 1) * (2 - (2 : ℚ) ^ (1 - 2 * (g : ℤ))) := by
        rintro τ (rfl | rfl)
        · unfold hurwitzDist3Formula
          simp only [show ¬(cyc1 = 1) by decide,
            show ¬(cyc1 = s01 ∨ cyc1 = s02 ∨ cyc1 = s12) by decide,
            ↓reduceIte, pow_zero, mul_one]; ring
        · unfold hurwitzDist3Formula
          simp only [show ¬(cyc2 = 1) by decide,
            show ¬(cyc2 = s01 ∨ cyc2 = s02 ∨ cyc2 = s12) by decide,
            ↓reduceIte, pow_zero, mul_one]; ring
      have hfs : ∀ τ : Equiv.Perm (Fin 3), τ = s01 ∨ τ = s02 ∨ τ = s12 →
          hurwitzDist3Formula g 0 τ = 0 := by
        rintro τ (rfl | rfl | rfl)
        · unfold hurwitzDist3Formula; simp [show ¬(s01 = 1) by decide]
        · unfold hurwitzDist3Formula; simp [show ¬(s02 = 1) by decide]
        · unfold hurwitzDist3Formula; simp [show ¬(s12 = 1) by decide]
      have hp6 : (6 : ℚ) ^ (2 * ((g + 1 : ℕ) : ℤ) - 1) = 36 * (6 : ℚ) ^ (2 * (g : ℤ) - 1) := by
        rw [show 2 * ((g + 1 : ℕ) : ℤ) - 1 = (2 * (g : ℤ) - 1) + 2 by push_cast; ring,
          zpow_add₀ (by norm_num : (6 : ℚ) ≠ 0)]; norm_num; ring
      have hp2a : (2 : ℚ) ^ (2 - 2 * (g : ℤ)) = 2 * (2 : ℚ) ^ (1 - 2 * (g : ℤ)) := by
        rw [show (2 - 2 * (g : ℤ) : ℤ) = (1 - 2 * (g : ℤ)) + 1 by ring,
          zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; norm_num; ring
      have hp2b : (2 : ℚ) ^ (2 - 2 * ((g + 1 : ℕ) : ℤ)) = (1 / 2 : ℚ) * (2 : ℚ) ^ (1 - 2 * (g : ℤ)) := by
        rw [show (2 - 2 * ((g + 1 : ℕ) : ℤ) : ℤ) = (1 - 2 * (g : ℤ)) + (-1) by push_cast; ring,
          zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; norm_num; ring
      have hp2c : (2 : ℚ) ^ (1 - 2 * ((g + 1 : ℕ) : ℤ)) = (1 / 4 : ℚ) * (2 : ℚ) ^ (1 - 2 * (g : ℤ)) := by
        rw [show (1 - 2 * ((g + 1 : ℕ) : ℤ) : ℤ) = (1 - 2 * (g : ℤ)) + (-2) by push_cast; ring,
          zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; norm_num; ring
      rcases perm3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [mul_one, hf1, hfc cyc1 (Or.inl rfl), hfc cyc2 (Or.inr rfl)]
        unfold hurwitzDist3Formula; simp only [↓reduceIte, pow_zero, mul_one, hp6, hp2a, hp2b]; ring
      · have m : cyc1 * s01 = s02 ∧ cyc2 * s01 = s12 := by decide
        rw [one_mul, m.1, m.2, hfs s01 (Or.inl rfl), hfs s02 (Or.inr (Or.inl rfl)),
          hfs s12 (Or.inr (Or.inr rfl))]
        unfold hurwitzDist3Formula; simp [show ¬(s01 = 1) by decide]
      · have m : cyc1 * s02 = s12 ∧ cyc2 * s02 = s01 := by decide
        rw [one_mul, m.1, m.2, hfs s02 (Or.inr (Or.inl rfl)), hfs s12 (Or.inr (Or.inr rfl)),
          hfs s01 (Or.inl rfl)]
        unfold hurwitzDist3Formula; simp [show ¬(s02 = 1) by decide]
      · have m : cyc1 * s12 = s01 ∧ cyc2 * s12 = s02 := by decide
        rw [one_mul, m.1, m.2, hfs s12 (Or.inr (Or.inr rfl)), hfs s01 (Or.inl rfl),
          hfs s02 (Or.inr (Or.inl rfl))]
        unfold hurwitzDist3Formula; simp [show ¬(s12 = 1) by decide]
      · have m : cyc1 * cyc1 = cyc2 ∧ cyc2 * cyc1 = 1 := by decide
        rw [one_mul, m.1, m.2, hf1, hfc cyc1 (Or.inl rfl), hfc cyc2 (Or.inr rfl)]
        unfold hurwitzDist3Formula
        simp only [show ¬(cyc1 = 1) by decide, show ¬(cyc1 = s01 ∨ cyc1 = s02 ∨ cyc1 = s12) by decide,
          ↓reduceIte, pow_zero, mul_one, hp6, hp2a, hp2c]; ring
      · have m : cyc1 * cyc2 = 1 ∧ cyc2 * cyc2 = cyc1 := by decide
        rw [one_mul, m.1, m.2, hf1, hfc cyc1 (Or.inl rfl), hfc cyc2 (Or.inr rfl)]
        unfold hurwitzDist3Formula
        simp only [show ¬(cyc2 = 1) by decide, show ¬(cyc2 = s01 ∨ cyc2 = s02 ∨ cyc2 = s12) by decide,
          ↓reduceIte, pow_zero, mul_one, hp6, hp2a, hp2c]; ring
  have hdist_all : ∀ b (σ : Equiv.Perm (Fin 3)),
      (hurwitzDist 3 g b σ : ℚ) = hurwitzDist3Formula g b σ := by
    intro b; induction b with
    | zero => exact hdist_b0 g
    | succ b ih =>
      intro σ; rw [hurwitzDist_succ_b]; push_cast
      simp_rw [ih]
      rw [sum_swaps3_eq (fun x => hurwitzDist3Formula g b (σ * x⁻¹))]
      have h1 : ∀ τ : Equiv.Perm (Fin 3), τ = s01 ∨ τ = s02 ∨ τ = s12 →
          hurwitzDist3Formula g b τ = (6 : ℚ) ^ (2 * (g : ℤ) - 1) * ((3 : ℚ) ^ b - (-3 : ℚ) ^ b) := by
        rintro τ (rfl | rfl | rfl)
        · unfold hurwitzDist3Formula; simp [show ¬(s01 = 1) by decide]
        · unfold hurwitzDist3Formula; simp [show ¬(s02 = 1) by decide]
        · unfold hurwitzDist3Formula; simp [show ¬(s12 = 1) by decide]
      have hc : ∀ τ : Equiv.Perm (Fin 3), τ = cyc1 ∨ τ = cyc2 →
          hurwitzDist3Formula g b τ = (6 : ℚ) ^ (2 * (g : ℤ) - 1) *
            ((3 : ℚ) ^ b + (-3 : ℚ) ^ b - (2 : ℚ) ^ (1 - 2 * (g : ℤ)) * (0 : ℚ) ^ b) := by
        rintro τ (rfl | rfl)
        · unfold hurwitzDist3Formula
          simp only [show ¬(cyc1 = 1) by decide,
            show ¬(cyc1 = s01 ∨ cyc1 = s02 ∨ cyc1 = s12) by decide, ↓reduceIte]
        · unfold hurwitzDist3Formula
          simp only [show ¬(cyc2 = 1) by decide,
            show ¬(cyc2 = s01 ∨ cyc2 = s02 ∨ cyc2 = s12) by decide, ↓reduceIte]
      have hp2a : (2 : ℚ) ^ (2 - 2 * (g : ℤ)) = 2 * (2 : ℚ) ^ (1 - 2 * (g : ℤ)) := by
        rw [show (2 - 2 * (g : ℤ) : ℤ) = (1 - 2 * (g : ℤ)) + 1 by ring,
          zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; norm_num; ring
      rcases perm3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
      · have t : (1 : Equiv.Perm (Fin 3)) * s01⁻¹ = s01 ∧ (1 : Equiv.Perm (Fin 3)) * s02⁻¹ = s02 ∧
            (1 : Equiv.Perm (Fin 3)) * s12⁻¹ = s12 := by decide
        rw [t.1, t.2.1, t.2.2, h1 s01 (Or.inl rfl), h1 s02 (Or.inr (Or.inl rfl)), h1 s12 (Or.inr (Or.inr rfl))]
        unfold hurwitzDist3Formula; simp only [↓reduceIte, zero_pow (Nat.succ_ne_zero b), mul_zero, add_zero]
        rw [pow_succ, pow_succ]; ring
      · have t : s01 * s01⁻¹ = 1 ∧ s01 * s02⁻¹ = cyc2 ∧ s01 * s12⁻¹ = cyc1 := by decide
        rw [t.1, t.2.1, t.2.2, hc cyc2 (Or.inr rfl), hc cyc1 (Or.inl rfl)]
        unfold hurwitzDist3Formula; simp only [show ¬(s01 = 1) by decide, true_or, ↓reduceIte, hp2a]
        rw [pow_succ, pow_succ]; ring
      · have t : s02 * s01⁻¹ = cyc1 ∧ s02 * s02⁻¹ = 1 ∧ s02 * s12⁻¹ = cyc2 := by decide
        rw [t.1, t.2.1, t.2.2, hc cyc1 (Or.inl rfl), hc cyc2 (Or.inr rfl)]
        unfold hurwitzDist3Formula; simp only [show ¬(s02 = 1) by decide, true_or, or_true, ↓reduceIte, hp2a]
        rw [pow_succ, pow_succ]; ring
      · have t : s12 * s01⁻¹ = cyc2 ∧ s12 * s02⁻¹ = cyc1 ∧ s12 * s12⁻¹ = 1 := by decide
        rw [t.1, t.2.1, t.2.2, hc cyc2 (Or.inr rfl), hc cyc1 (Or.inl rfl)]
        unfold hurwitzDist3Formula; simp only [show ¬(s12 = 1) by decide, or_true, ↓reduceIte, hp2a]
        rw [pow_succ, pow_succ]; ring
      · have t : cyc1 * s01⁻¹ = s02 ∧ cyc1 * s02⁻¹ = s12 ∧ cyc1 * s12⁻¹ = s01 := by decide
        rw [t.1, t.2.1, t.2.2, h1 s02 (Or.inr (Or.inl rfl)), h1 s12 (Or.inr (Or.inr rfl)), h1 s01 (Or.inl rfl)]
        unfold hurwitzDist3Formula
        simp only [show ¬(cyc1 = 1) by decide, show ¬(cyc1 = s01 ∨ cyc1 = s02 ∨ cyc1 = s12) by decide,
          ↓reduceIte, zero_pow (Nat.succ_ne_zero b), mul_zero, sub_zero]
        rw [pow_succ, pow_succ]; ring
      · have t : cyc2 * s01⁻¹ = s12 ∧ cyc2 * s02⁻¹ = s01 ∧ cyc2 * s12⁻¹ = s02 := by decide
        rw [t.1, t.2.1, t.2.2, h1 s12 (Or.inr (Or.inr rfl)), h1 s01 (Or.inl rfl), h1 s02 (Or.inr (Or.inl rfl))]
        unfold hurwitzDist3Formula
        simp only [show ¬(cyc2 = 1) by decide, show ¬(cyc2 = s01 ∨ cyc2 = s02 ∨ cyc2 = s12) by decide,
          ↓reduceIte, zero_pow (Nat.succ_ne_zero b), mul_zero, sub_zero]
        rw [pow_succ, pow_succ]; ring
  rw [hurwitzSpectral_n3]; unfold hurwitzWeighted hurwitzCount
  rw [hdist_all b 1]
  unfold hurwitzDist3Formula; simp only [↓reduceIte]
  have h6 : (1 / 6 : ℚ) ^ (2 - 2 * (g : ℤ)) = (6 : ℚ) ^ (2 * (g : ℤ) - 1) / 6 := by
    rw [one_div, inv_zpow, ← zpow_neg,
      show -(2 - 2 * (g : ℤ)) = (2 * (g : ℤ) - 1) - 1 by ring,
      zpow_sub₀ (by norm_num : (6 : ℚ) ≠ 0), zpow_one]
  have h3 : (1 / 3 : ℚ) ^ (2 - 2 * (g : ℤ)) =
      (6 : ℚ) ^ (2 * (g : ℤ) - 1) * (2 : ℚ) ^ (2 - 2 * (g : ℤ)) / 6 := by
    rw [show (1 / 3 : ℚ) = (1 / 6 : ℚ) * 2 by norm_num, mul_zpow, h6]; ring
  rw [h6, h3]; norm_num; ring

lemma hurwitzWeighted_one_eq_zero_n1 (g : ℕ) : hurwitzWeighted 1 g 1 = 0 := by
  rw [hurwitzWeighted_eq_spectral_n1, hurwitzSpectral_n1]; norm_num

lemma hurwitzWeighted_one_eq_zero_n2 (g : ℕ) : hurwitzWeighted 2 g 1 = 0 := by
  rw [hurwitzWeighted_eq_spectral_n2, hurwitzSpectral_n2]; norm_num

lemma hurwitzWeighted_one_eq_zero_n3 (g : ℕ) : hurwitzWeighted 3 g 1 = 0 := by
  rw [hurwitzWeighted_eq_spectral_n3, hurwitzSpectral_n3]; norm_num

end
end EverythingIsALie.Bridge.YangMills2DGrossTaylor
