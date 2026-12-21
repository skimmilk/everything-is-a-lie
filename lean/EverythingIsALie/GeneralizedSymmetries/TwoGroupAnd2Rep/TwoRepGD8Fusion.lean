/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.TwoRepGS3Fusion
import EverythingIsALie.GeneralizedSymmetries.SymTFT.NonAbelianSymTFTD8Lagrangian

/-!
# Concrete Higher 2-Fusion Ring `2Rep(D₈)`, `H²(D₈, U(1)) ≅ ℤ₂`, & `SymTFT` Davydov Bridge

Establishes the complete 3+1D non-invertible 2-representation symmetry structure for `D₈`:
1. **Shared Cyclic & Gauge Helpers:** `unit_pow_mod4`, `coboundary_of_cyclic_fin`,
   `coboundary_of_conj_cyclic`, `is2Cohomologous_of_two_gauges`.
2. **`H²(D₈, U(1)) ≅ ℤ₂` (`d8_h2_classification`, `d8H2Equiv`):** Explicit nontrivial 2-cocycle
   `psiD8` and complete classification of all normalized `U(1)`-valued 2-cocycles on `D₈`.
3. **Complete 11-Surface Classification (`d8Simple_bijective`):** All 11 simple surfaces of `2Rep(D₈)`
   (8 untwisted + 3 twisted on `V₄^s`, `V₄^{rs}`, `D₈`), including 2 invertible surfaces.
4. **SymTFT Davydov Bridge (`twoRepD8_equiv_symTFTD8_lagrangian`) & SPT Fusion (`twoRepD8_fusion_and_spt`):**
   Exact 11-element bijection to the 11 Davydov Lagrangian boundaries of `Z(Vec_{D₈}) = 𝒟(D₈)`,
   plus `V_SPT² = 1`, `V_SPT ⊠ C_{V4s} = C_{V4s,ψ}`, `V_SPT ⊠ C_{V4rs} = C_{V4rs,ψ}`, and
   `V_SPT ⊠ C_{ℤ₄} = C_{ℤ₄}`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.TwoRepG

open EverythingIsALie.GeneralizedSymmetries.RepD8
open EverythingIsALie.GeneralizedSymmetries.SymTFTD8 (D8)

/-! ### 1. Shared Cyclic, Power, & Gauge Helpers -/

theorem unit_pow_mod4 {γ : ℂ} (hγ4 : γ ^ 4 = 1) (m : ZMod 4) (n : ℕ)
    (hmn : (m : ZMod 4) = (n : ZMod 4)) : γ ^ m.val = γ ^ n := by
  have hd : m.val = n % 4 := by have := congrArg ZMod.val hmn; simpa [ZMod.val_natCast] using this
  have hnm : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  conv_rhs => rw [hnm]
  rw [hd, pow_add, pow_mul, hγ4, one_pow, one_mul]

theorem coboundary_of_cyclic_fin {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [Fintype H] (g : G) (hg : g ∈ H) (n : ℕ) (hn : Fintype.card H = n)
    (hcov : ∀ x ∈ H, ∃ k : Fin n, g ^ k.val = x) (ψ : Cocycle2Mult H) :
    Is2CoboundaryMult ψ.val :=
  is2CoboundaryMult_of_cyclic ⟨g, hg⟩ (fun x => by
    rcases hcov x.1 x.2 with ⟨⟨k, hk⟩, hkx⟩
    exact ⟨⟨k, hn ▸ hk⟩, Subtype.ext (by simpa using hkx.symm)⟩) ψ.isCocycle

theorem coboundary_of_conj_cyclic {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H H₀ : Subgroup G) [Fintype H] [Fintype H₀] (g : G) (hH : conjSubgroup g H = H₀) (a₀ : G) (ha₀ : a₀ ∈ H₀)
    (n : ℕ) (hn₀ : Fintype.card H₀ = n) (hcov₀ : ∀ y ∈ H₀, ∃ k : Fin n, a₀ ^ k.val = y)
    (ψ : Cocycle2Mult H) : Is2CoboundaryMult ψ.val := by
  classical
  have hn : Fintype.card H = n := by
    rw [← hn₀]
    exact (Fintype.card_congr ((MulAut.conj g).subgroupMap H).toEquiv).trans
      (Fintype.card_congr (Equiv.setCongr (congrArg SetLike.coe hH)))
  refine coboundary_of_cyclic_fin H (g⁻¹ * a₀ * g) (mem_of_conjSubgroup_eq hH ha₀) n hn (fun x hx => ?_) ψ
  rcases hcov₀ (g * x * g⁻¹) (conj_mem_of_conjSubgroup_eq hH hx) with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hpow : ∀ m : ℕ, (g⁻¹ * a₀ * g) ^ m = g⁻¹ * a₀ ^ m * g := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, ih]; group
  rw [hpow, hk]; group

theorem is2Cohomologous_of_two_gauges {G : Type*} [Group G]
    (ψ target : Cocycle2Mult G) {ε₁ ε₂ : G → ℂ} (δ : G → ℂ)
    (hε₁ : ∀ x, ‖ε₁ x‖ = 1) (hε₁1 : ε₁ 1 = 1) (hε₂ : ∀ x, ‖ε₂ x‖ = 1) (hε₂1 : ε₂ 1 = 1)
    (hδ : ∀ x, ‖δ x‖ = 1)
    (hφ : ∀ x y, ((ψ.gauge ε₁ hε₁ hε₁1).gauge ε₂ hε₂ hε₂1).val x y =
      target.val x y * coboundary2Mult δ x y) :
    Is2CohomologousMult ψ.val target.val := by
  let ψ₁ := ψ.gauge ε₁ hε₁ hε₁1
  let φ := ψ₁.gauge ε₂ hε₂ hε₂1
  refine ⟨fun x => δ x * ε₂ x * ε₁ x, fun x => by simp only [norm_mul, hδ, hε₂, hε₁, mul_one], fun a b => ?_⟩
  have h1 : ψ₁.val a b = φ.val a b * coboundary2Mult ε₂ a b :=
    unit_eq_of_mul_star_eq_one (by unfold coboundary2Mult; simp only [norm_mul, norm_star, φ.isCocycle.unit, hε₂, mul_one])
      (by change ψ₁.val a b * star (ψ₁.val a b * star (coboundary2Mult ε₂ a b) * coboundary2Mult ε₂ a b) = 1
          rw [mul_assoc, unit_star_mul (by unfold coboundary2Mult; simp only [norm_mul, norm_star, hε₂, mul_one]), mul_one]
          exact unit_mul_star (ψ₁.isCocycle.unit a b))
  have h2 : ψ.val a b = ψ₁.val a b * coboundary2Mult ε₁ a b :=
    unit_eq_of_mul_star_eq_one (by unfold coboundary2Mult; simp only [norm_mul, norm_star, ψ₁.isCocycle.unit, hε₁, mul_one])
      (by change ψ.val a b * star (ψ.val a b * star (coboundary2Mult ε₁ a b) * coboundary2Mult ε₁ a b) = 1
          rw [mul_assoc, unit_star_mul (by unfold coboundary2Mult; simp only [norm_mul, norm_star, hε₁, mul_one]), mul_one]
          exact unit_mul_star (ψ.isCocycle.unit a b))
  rw [h2, h1, hφ a b]; unfold coboundary2Mult; simp only [star_mul]; ring

/-! ### 2. `D₈` Parametrization, Explicit Nontrivial 2-Cocycle `psiD8`, and `H²(D₈, U(1)) ≅ ℤ₂` -/

/-- Canonical semidirect parametrization `ℤ₄ ⋊ ℤ₂ ≃ D₈`, `(i, j) ↦ r^i s^j`. -/
def d8Elem (p : ZMod 4 × ZMod 2) : D8 :=
  if p.2 = 0 then DihedralGroup.r p.1 else DihedralGroup.sr (-p.1)

def d8Rot : D8 → ZMod 4 | .r i => i | .sr i => -i
def d8Ref : D8 → Bool | .r _ => false | .sr _ => true

private lemma d8Elem_bijective : Function.Bijective d8Elem := ⟨by decide, fun g => by revert g; decide⟩

private lemma d8Elem_mul (i k : ZMod 4) (j l : ZMod 2) :
    d8Elem (i, j) * d8Elem (k, l) = d8Elem (if j = 0 then i + k else i - k, j + l) := by
  revert i k j l; decide

/-- Explicit normalized `U(1)`-valued nontrivial 2-cocycle `ψ_{D₈} ∈ H²(D₈, U(1)) ≅ ℤ₂`:
`ψ_{D₈}(r^i s^j, r^k s^l) = I^{j · k}`. -/
def psiD8 : Cocycle2Mult D8 where
  val x y := if d8Ref x then Complex.I ^ (d8Rot y).val else 1
  isCocycle :=
    { unit := fun _ _ => by split_ifs <;> simp
      norm_left := fun _ => by change (if d8Ref (DihedralGroup.r 0) then _ else 1) = 1; simp [d8Ref]
      norm_right := fun x => by
        change (if d8Ref x then Complex.I ^ (d8Rot (DihedralGroup.r 0)).val else 1) = 1
        split_ifs <;> simp [d8Rot]
      cocycle := fun x y z => by
        rcases d8Elem_bijective.2 x with ⟨⟨i, j⟩, rfl⟩
        rcases d8Elem_bijective.2 y with ⟨⟨k, l⟩, rfl⟩
        rcases d8Elem_bijective.2 z with ⟨⟨m, n⟩, rfl⟩
        rw [d8Elem_mul, d8Elem_mul]
        have hrot : ∀ a b, d8Rot (d8Elem (a, b)) = a := by decide
        have href : ∀ a b, d8Ref (d8Elem (a, b)) = (b == 1) := by decide
        rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) j with rfl | rfl <;>
        rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) l with rfl | rfl
        · simp [href]
        · simp [href]
        · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, hrot, href, add_zero, beq_self_eq_true,
            show ((0 : ZMod 2) == 1) = false by decide, Bool.false_eq_true, mul_one]
          rw [← pow_add, unit_pow_mod4 Complex.I_pow_four (k + m) (k.val + m.val) (by simp)]
        · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, hrot, href,
            show (1 : ZMod 2) + 1 = 0 by decide, show ((0 : ZMod 2) == 1) = false by decide,
            Bool.false_eq_true, beq_self_eq_true, mul_one]
          rw [← pow_add, ← unit_pow_mod4 Complex.I_pow_four ((k - m) + m) ((k - m).val + m.val) (by simp), sub_add_cancel] }

private lemma d8_coboundary_I (x y : D8) :
    coboundary2Mult (fun z => Complex.I ^ (d8Rot z).val) x y =
      if d8Ref x then (-1 : ℂ) ^ (d8Rot y).val else 1 := by
  rcases d8Elem_bijective.2 x with ⟨⟨i, j⟩, rfl⟩; rcases d8Elem_bijective.2 y with ⟨⟨k, l⟩, rfl⟩
  unfold coboundary2Mult; rw [d8Elem_mul]
  have hrot : ∀ a b, d8Rot (d8Elem (a, b)) = a := by decide
  have href : ∀ a b, d8Ref (d8Elem (a, b)) = (b == 1) := by decide
  rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) j with rfl | rfl
  · simp only [↓reduceIte, hrot, href, show ((0 : ZMod 2) == 1) = false by decide, Bool.false_eq_true]
    rw [unit_pow_mod4 Complex.I_pow_four (i + k) (i.val + k.val) (by simp), pow_add, star_mul]
    calc _ = (Complex.I ^ i.val * star (Complex.I ^ i.val)) * (Complex.I ^ k.val * star (Complex.I ^ k.val)) := by ring
      _ = 1 := by rw [unit_mul_star (by simp), unit_mul_star (by simp), mul_one]
  · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, hrot, href, beq_self_eq_true]
    have hsub : Complex.I ^ (i - k).val * Complex.I ^ k.val = Complex.I ^ i.val := by
      rw [← pow_add, ← unit_pow_mod4 Complex.I_pow_four ((i - k) + k) ((i - k).val + k.val) (by simp), sub_add_cancel]
    have hst : star (Complex.I ^ (i - k).val) = Complex.I ^ k.val * star (Complex.I ^ i.val) := by
      apply unit_eq_of_mul_star_eq_one (by simp); rw [star_mul, star_star, ← hsub]
      calc _ = (Complex.I ^ (i - k).val * star (Complex.I ^ (i - k).val)) *
            (Complex.I ^ k.val * star (Complex.I ^ k.val)) := by ring
        _ = 1 := by rw [unit_mul_star (by simp), unit_mul_star (by simp), mul_one]
    rw [hst]
    calc Complex.I ^ i.val * Complex.I ^ k.val * (Complex.I ^ k.val * star (Complex.I ^ i.val)) =
          (Complex.I ^ i.val * star (Complex.I ^ i.val)) * (Complex.I ^ 2) ^ k.val := by ring
      _ = (-1 : ℂ) ^ k.val := by rw [unit_mul_star (by simp), Complex.I_sq, one_mul]

private lemma psiD8_conj_comm_ratio (g : D8) (m : ZMod 4) :
    psiD8.val (g⁻¹ * DihedralGroup.sr m * g) (g⁻¹ * DihedralGroup.r 2 * g) *
      star (psiD8.val (g⁻¹ * DihedralGroup.r 2 * g) (g⁻¹ * DihedralGroup.sr m * g)) = -1 := by
  have hz : g⁻¹ * DihedralGroup.r 2 * g = DihedralGroup.r 2 := by revert g; decide
  have href : d8Ref (g⁻¹ * DihedralGroup.sr m * g) = true := by revert g m; decide
  rw [hz]; dsimp only [psiD8]; rw [href]; simp [d8Ref, d8Rot, show (2 : ZMod 4).val = 2 by decide]

/-- All 11 Davydov subgroup carriers lifted to `Subgroup D8`. -/
abbrev d8Sub (i : Fin 11) : Subgroup D8 :=
  subgroupOfFinset (SymTFTD8.davydovSubgroup i)
    (SymTFTD8.davydovSubgroup_is_subgroup i).1
    (SymTFTD8.davydovSubgroup_is_subgroup i).2.1
    (SymTFTD8.davydovSubgroup_is_subgroup i).2.2

/-- **`H²(D₈, U(1)) ≅ ℤ₂`:** Every normalized `U(1)`-valued 2-cocycle on `D₈` is cohomologous
either to `1` or to `psiD8`, and `psiD8` is nontrivial. -/
theorem d8_h2_classification :
    (∀ ψ : Cocycle2Mult D8,
      Is2CohomologousMult ψ.val (1 : Cocycle2Mult D8).val ∨ Is2CohomologousMult ψ.val psiD8.val) ∧
    ¬ Is2CohomologousMult psiD8.val (1 : Cocycle2Mult D8).val := by
  refine ⟨fun ψ => ?_, fun h => ?_⟩
  · let r : D8 := DihedralGroup.r 1; let s : D8 := DihedralGroup.sr 0
    rcases coboundary_of_cyclic_fin (d8Sub 4) r (by decide) 4 (by rw [card_subgroupOfFinset]; decide)
        (by intro x hx; revert x hx; decide) (Cocycle2Mult.pullback (d8Sub 4).subtype ψ) with ⟨ε₀, hε₀, hε₀_eq⟩
    have hε₀1 : ε₀ 1 = 1 := by
      have h0 := hε₀_eq 1 1; change ψ.val 1 1 = 1 * (ε₀ 1 * ε₀ 1 * star (ε₀ 1)) at h0
      rw [ψ.isCocycle.norm_left, one_mul, mul_assoc, unit_mul_star (hε₀ 1), mul_one] at h0; exact h0.symm
    let ε₁ : D8 → ℂ := fun x => if hx : x ∈ d8Sub 4 then ε₀ ⟨x, hx⟩ else 1
    have hε₁_u : ∀ x, ‖ε₁ x‖ = 1 := fun x => by dsimp [ε₁]; split_ifs <;> simp [hε₀]
    have hε₁_1 : ε₁ 1 = 1 := by simp only [ε₁, (d8Sub 4).one_mem, ↓reduceDIte]; exact hε₀1
    let ψ₁ := ψ.gauge ε₁ hε₁_u hε₁_1
    have hψ₁_R : ∀ a b : D8, a ∈ d8Sub 4 → b ∈ d8Sub 4 → ψ₁.val a b = 1 := fun a b ha hb => by
      have h0 := hε₀_eq ⟨a, ha⟩ ⟨b, hb⟩; change ψ.val a b = 1 * coboundary2Mult ε₀ ⟨a, ha⟩ ⟨b, hb⟩ at h0; rw [one_mul] at h0
      change ψ.val a b * star (ε₁ a * ε₁ b * star (ε₁ (a * b))) = 1
      simp only [ε₁, ha, hb, (d8Sub 4).mul_mem ha hb, ↓reduceDIte]
      rw [h0]; exact unit_mul_star (by unfold coboundary2Mult; simp only [norm_mul, norm_star, hε₀, mul_one])
    rcases exists_unit_pow_eq (ψ₁.isCocycle.unit s s) (by decide : 0 < 2) with ⟨u, hu, hu2⟩
    let ε₂ : D8 → ℂ := fun x => if d8Ref x then u * star (ψ₁.val (DihedralGroup.r (d8Rot x)) s) else 1
    have hε₂_u : ∀ x, ‖ε₂ x‖ = 1 := fun x => by dsimp [ε₂]; split_ifs <;> simp [hu, ψ₁.isCocycle.unit]
    have hε₂_0 : ∀ i : ZMod 4, ε₂ (d8Elem (i, 0)) = 1 := fun i => by simp [ε₂, d8Elem, d8Ref]
    have hε₂_1 : ∀ i : ZMod 4, ε₂ (d8Elem (i, 1)) = u * star (ψ₁.val (DihedralGroup.r i) s) := fun i => by
      simp [ε₂, d8Elem, d8Ref, d8Rot]
    have hε₂_one : ε₂ 1 = 1 := by simpa [d8Elem] using hε₂_0 0
    let φ := ψ₁.gauge ε₂ hε₂_u hε₂_one
    have hmemR : ∀ i : ZMod 4, d8Elem (i, 0) ∈ d8Sub 4 := by decide
    have hφ_R : ∀ i k : ZMod 4, φ.val (d8Elem (i, 0)) (d8Elem (k, 0)) = 1 := fun i k => by
      change ψ₁.val _ _ * star (ε₂ (d8Elem (i, 0)) * ε₂ (d8Elem (k, 0)) * star (ε₂ (d8Elem (i, 0) * d8Elem (k, 0)))) = 1
      rw [hψ₁_R _ _ (hmemR i) (hmemR k), d8Elem_mul]; simp only [↓reduceIte, add_zero, hε₂_0]; simp
    have hεs : ε₂ s = u := by
      have h0 := hε₂_1 0; rw [show d8Elem (0, 1) = s by decide] at h0; simpa [ψ₁.isCocycle.norm_left] using h0
    have hφ_rs : ∀ i : ZMod 4, φ.val (d8Elem (i, 0)) s = 1 := fun i => by
      have hmul : d8Elem (i, 0) * s = d8Elem (i, 1) := by rw [← show d8Elem (0, 1) = s by decide, d8Elem_mul]; simp
      change ψ₁.val _ _ * star (ε₂ (d8Elem (i, 0)) * ε₂ s * star (ε₂ (d8Elem (i, 0) * s))) = 1
      rw [hmul, hε₂_0, hεs, hε₂_1, show d8Elem (i, 0) = DihedralGroup.r i by simp [d8Elem]]
      simp only [one_mul, star_mul, star_star]
      calc _ = (ψ₁.val (DihedralGroup.r i) s * star (ψ₁.val (DihedralGroup.r i) s)) * (u * star u) := by ring
        _ = 1 := by rw [unit_mul_star (ψ₁.isCocycle.unit _ _), unit_mul_star hu, mul_one]
    have hφ_ss : φ.val s s = 1 := by
      change ψ₁.val s s * star (ε₂ s * ε₂ s * star (ε₂ (s * s))) = 1
      rw [show s * s = 1 by decide, hε₂_one, hεs, star_one, mul_one, ← pow_two, hu2]
      exact unit_mul_star (ψ₁.isCocycle.unit s s)
    have hφ_left0 : ∀ (i k : ZMod 4) (l : ZMod 2), φ.val (d8Elem (i, 0)) (d8Elem (k, l)) = 1 := fun i k l => by
      rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) l with rfl | rfl
      · exact hφ_R i k
      · have c := φ.isCocycle.cocycle (d8Elem (i, 0)) (d8Elem (k, 0)) s
        have hm1 : d8Elem (i, 0) * d8Elem (k, 0) = d8Elem (i + k, 0) := by simpa using d8Elem_mul i k 0 0
        have hm2 : d8Elem (k, 0) * s = d8Elem (k, 1) := by rw [← show d8Elem (0, 1) = s by decide, d8Elem_mul]; simp
        rw [hφ_R i k, hm1, hφ_rs (i + k), hm2, hφ_rs k, one_mul, mul_one] at c; exact c.symm
    have hφ_shift : ∀ (i : ZMod 4) (x : D8), φ.val (d8Elem (i, 1)) x = φ.val s x := fun i x => by
      have hmul : d8Elem (i, 0) * s = d8Elem (i, 1) := by rw [← show d8Elem (0, 1) = s by decide, d8Elem_mul]; simp
      have c := φ.isCocycle.cocycle (d8Elem (i, 0)) s x
      rcases d8Elem_bijective.2 (s * x) with ⟨⟨k, l⟩, hkl⟩
      rw [hφ_rs i, hmul, ← hkl, hφ_left0 i k l, one_mul, one_mul] at c; exact c
    let α : ℂ := φ.val s r
    have hφ_sr : ∀ k : ZMod 4, φ.val s (d8Elem (k, 0)) = α ^ k.val := by
      have h0 : φ.val s (d8Elem (0, 0)) = 1 := by simpa [d8Elem] using φ.isCocycle.norm_right s
      have h1 : φ.val s (d8Elem (1, 0)) = α := by simp [d8Elem, α, r]
      have h2 : φ.val s (d8Elem (2, 0)) = α ^ 2 := by
        have c := φ.isCocycle.cocycle s r r
        rw [show s * r = d8Elem (3, 1) by decide, hφ_shift 3 r, show r * r = d8Elem (2, 0) by decide,
          show φ.val r r = 1 from by simpa [d8Elem, r] using hφ_R 1 1, mul_one, ← pow_two] at c; exact c.symm
      have h3 : φ.val s (d8Elem (3, 0)) = α ^ 3 := by
        have c := φ.isCocycle.cocycle s r (d8Elem (2, 0))
        rw [show s * r = d8Elem (3, 1) by decide, hφ_shift 3 (d8Elem (2, 0)), h2,
          show r * d8Elem (2, 0) = d8Elem (3, 0) by decide,
          show φ.val r (d8Elem (2, 0)) = 1 from by simpa [d8Elem, r] using hφ_R 1 2, mul_one] at c
        calc φ.val s (d8Elem (3, 0)) = α * α ^ 2 := c.symm
          _ = α ^ 3 := by ring
      intro k; rcases (by decide : ∀ v : ZMod 4, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) k with rfl | rfl | rfl | rfl
      · simpa using h0
      · simpa [show (1 : ZMod 4).val = 1 by decide] using h1
      · simpa [show (2 : ZMod 4).val = 2 by decide] using h2
      · simpa [show (3 : ZMod 4).val = 3 by decide] using h3
    have hα4 : α ^ 4 = 1 := by
      have c := φ.isCocycle.cocycle s r (d8Elem (3, 0))
      rw [show s * r = d8Elem (3, 1) by decide, hφ_shift 3 (d8Elem (3, 0)), hφ_sr 3,
        show r * d8Elem (3, 0) = 1 by decide, φ.isCocycle.norm_right,
        show φ.val r (d8Elem (3, 0)) = 1 from by simpa [d8Elem, r] using hφ_R 1 3, mul_one] at c
      calc α ^ 4 = α * α ^ (3 : ZMod 4).val := by rw [show (3 : ZMod 4).val = 3 by decide]; ring
        _ = 1 := c
    have hφ_left1 : ∀ (i k : ZMod 4) (l : ZMod 2), φ.val (d8Elem (i, 1)) (d8Elem (k, l)) = α ^ k.val := fun i k l => by
      rw [hφ_shift i]; rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) l with rfl | rfl
      · exact hφ_sr k
      · have c := φ.isCocycle.cocycle s (d8Elem (k, 0)) s
        have hsk : s * d8Elem (k, 0) = d8Elem (-k, 1) := by rw [← show d8Elem (0, 1) = s by decide, d8Elem_mul]; simp
        have hks : d8Elem (k, 0) * s = d8Elem (k, 1) := by rw [← show d8Elem (0, 1) = s by decide, d8Elem_mul]; simp
        rw [hsk, hφ_shift (-k) s, hφ_ss, hks, hφ_rs k, mul_one, mul_one] at c; rw [← c, hφ_sr k]
    have hα_cases : α = 1 ∨ α = -1 ∨ α = Complex.I ∨ α = -Complex.I := by
      rcases sq_eq_one_iff.mp (show (α ^ 2) ^ 2 = 1 by calc (α ^ 2) ^ 2 = α ^ 4 := by ring
        _ = 1 := hα4) with h1 | hm1
      · rcases sq_eq_one_iff.mp h1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases sq_eq_one_iff.mp (show (α * Complex.I) ^ 2 = 1 by
            calc (α * Complex.I) ^ 2 = α ^ 2 * Complex.I ^ 2 := by ring
              _ = 1 := by rw [hm1, Complex.I_sq]; ring) with h | h
        · right; right; right; calc α = (α * Complex.I) * (-Complex.I) := by rw [mul_assoc]; simp
            _ = -Complex.I := by rw [h, one_mul]
        · right; right; left; calc α = (α * Complex.I) * (-Complex.I) := by rw [mul_assoc]; simp
            _ = Complex.I := by rw [h]; ring
    have hφ_form : ∀ x y : D8, φ.val x y = if d8Ref x then α ^ (d8Rot y).val else 1 := fun x y => by
      rcases d8Elem_bijective.2 x with ⟨⟨i, j⟩, rfl⟩; rcases d8Elem_bijective.2 y with ⟨⟨k, l⟩, rfl⟩
      have hrot : d8Rot (d8Elem (k, l)) = k := by revert k l; decide
      have href : d8Ref (d8Elem (i, j)) = (j == 1) := by revert i j; decide
      rw [hrot, href]; rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) j with rfl | rfl
      · simpa using hφ_left0 i k l
      · simpa using hφ_left1 i k l
    rcases hα_cases with hα | hα | hα | hα
    · left; exact is2Cohomologous_of_two_gauges ψ 1 (fun _ => 1) hε₁_u hε₁_1 hε₂_u hε₂_one (fun _ => by simp) fun x y => by
        change φ.val x y = _; rw [hφ_form, hα]
        change (if d8Ref x then (1 : ℂ) ^ _ else 1) = 1 * coboundary2Mult (fun _ => 1) x y; simp [coboundary2Mult]
    · left; exact is2Cohomologous_of_two_gauges ψ 1 (fun z => Complex.I ^ (d8Rot z).val) hε₁_u hε₁_1 hε₂_u hε₂_one
        (fun _ => by simp) fun x y => by
        change φ.val x y = _; rw [hφ_form, hα, d8_coboundary_I]
        change (if d8Ref x then (-1 : ℂ) ^ _ else 1) = 1 * (if d8Ref x then (-1 : ℂ) ^ _ else 1); simp
    · right; exact is2Cohomologous_of_two_gauges ψ psiD8 (fun _ => 1) hε₁_u hε₁_1 hε₂_u hε₂_one (fun _ => by simp) fun x y => by
        change φ.val x y = _; rw [hφ_form, hα]
        change (if d8Ref x then Complex.I ^ _ else 1) =
          (if d8Ref x then Complex.I ^ _ else 1) * coboundary2Mult (fun _ => 1) x y; simp [coboundary2Mult]
    · right; exact is2Cohomologous_of_two_gauges ψ psiD8 (fun z => Complex.I ^ (d8Rot z).val) hε₁_u hε₁_1 hε₂_u hε₂_one
        (fun _ => by simp) fun x y => by
        change φ.val x y = _; rw [hφ_form, hα, d8_coboundary_I]
        change (if d8Ref x then (-Complex.I) ^ (d8Rot y).val else 1) =
          (if d8Ref x then Complex.I ^ (d8Rot y).val else 1) * (if d8Ref x then (-1 : ℂ) ^ (d8Rot y).val else 1)
        split_ifs
        · rw [← mul_pow]; congr 1; ring
        · ring
  · have := comm_ratio_eq_of_cohomologous h (by decide : DihedralGroup.sr 0 * DihedralGroup.r 2 = DihedralGroup.r 2 * DihedralGroup.sr 0)
    have hr := psiD8_conj_comm_ratio 1 0; simp only [inv_one, one_mul, mul_one] at hr
    rw [hr] at this; change (-1 : ℂ) = 1 * star (1 : ℂ) at this; norm_num at this

/-- Exact bijection `Fin 2 ≃ H2U1 D8`. -/
noncomputable def d8H2Equiv : Fin 2 ≃ H2U1 D8 :=
  Equiv.ofBijective (fun | 0 => (1 : H2U1 D8) | 1 => Quotient.mk (cocycle2Setoid D8) psiD8)
    ⟨fun i j h => by
       fin_cases i <;> fin_cases j <;> first | rfl |
         (exfalso; exact d8_h2_classification.2 (Quotient.exact h)) |
         (exfalso; exact d8_h2_classification.2 (is2CohomologousMult_symm (Quotient.exact h))),
     fun c => Quotient.inductionOn c fun ψ => by
       rcases d8_h2_classification.1 ψ with h | h
       · exact ⟨0, (Quotient.sound h).symm⟩
       · exact ⟨1, (Quotient.sound h).symm⟩⟩

/-! ### 3. Complete 11-Surface Classification of `2Rep(D₈)`, Fusion Rules, & SymTFT Davydov Bridge -/

/-- The 11 simple surfaces of `2Rep(D₈)`, aligned index-for-index with `SymTFTD8.lagrangianFamily`. -/
def d8Pair : Fin 11 → OstrikPair D8
  | 6 => ⟨d8Sub 6, Cocycle2Mult.pullback (d8Sub 6).subtype psiD8⟩
  | 8 => ⟨d8Sub 8, Cocycle2Mult.pullback (d8Sub 8).subtype psiD8⟩
  | 10 => ⟨d8Sub 10, Cocycle2Mult.pullback (d8Sub 10).subtype psiD8⟩
  | i => ⟨d8Sub i, 1⟩

def d8Simple (i : Fin 11) : SimpleTwoRep D8 := Quotient.mk (ostrikSetoid D8) (d8Pair i)
noncomputable def d8K0 (i : Fin 11) : TwoRepK0 D8 := TwoRepK0.ofSimple (d8Simple i)

private lemma d8_subgroup_conj (H : Subgroup D8) :
    ∃ i ∈ ({0, 1, 2, 3, 4, 5, 7, 9} : Finset (Fin 11)), ∃ g : D8, conjSubgroup g H = d8Sub i := by
  have hcov : ∀ x : D8, x = .r 0 ∨ x = .r 1 ∨ x = .r 2 ∨ x = .r 3 ∨
      x = .sr 0 ∨ x = .sr 1 ∨ x = .sr 2 ∨ x = .sr 3 := by decide
  have h1 : DihedralGroup.r (0 : ZMod 4) ∈ H := H.one_mem
  have hchk1 : ∀ (i : Fin 11),
      (.r 0 ∈ H ↔ .r 0 ∈ SymTFTD8.davydovSubgroup i) → (.r 1 ∈ H ↔ .r 1 ∈ SymTFTD8.davydovSubgroup i) →
      (.r 2 ∈ H ↔ .r 2 ∈ SymTFTD8.davydovSubgroup i) → (.r 3 ∈ H ↔ .r 3 ∈ SymTFTD8.davydovSubgroup i) →
      (.sr 0 ∈ H ↔ .sr 0 ∈ SymTFTD8.davydovSubgroup i) → (.sr 1 ∈ H ↔ .sr 1 ∈ SymTFTD8.davydovSubgroup i) →
      (.sr 2 ∈ H ↔ .sr 2 ∈ SymTFTD8.davydovSubgroup i) → (.sr 3 ∈ H ↔ .sr 3 ∈ SymTFTD8.davydovSubgroup i) →
      conjSubgroup (1 : D8) H = d8Sub i := fun i e0 e1 e2 e3 f0 f1 f2 f3 => by
    ext x; rw [mem_conjSubgroup_iff, mem_subgroupOfFinset, inv_one, one_mul, mul_one]
    rcases hcov x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hchkr : ∀ (i : Fin 11),
      (.r 0 ∈ H ↔ .r 0 ∈ SymTFTD8.davydovSubgroup i) → (.r 1 ∈ H ↔ .r 1 ∈ SymTFTD8.davydovSubgroup i) →
      (.r 2 ∈ H ↔ .r 2 ∈ SymTFTD8.davydovSubgroup i) → (.r 3 ∈ H ↔ .r 3 ∈ SymTFTD8.davydovSubgroup i) →
      (.sr 2 ∈ H ↔ .sr 0 ∈ SymTFTD8.davydovSubgroup i) → (.sr 3 ∈ H ↔ .sr 1 ∈ SymTFTD8.davydovSubgroup i) →
      (.sr 0 ∈ H ↔ .sr 2 ∈ SymTFTD8.davydovSubgroup i) → (.sr 1 ∈ H ↔ .sr 3 ∈ SymTFTD8.davydovSubgroup i) →
      conjSubgroup (DihedralGroup.r 1) H = d8Sub i := fun i e0 e1 e2 e3 f0 f1 f2 f3 => by
    ext x; rw [mem_conjSubgroup_iff, mem_subgroupOfFinset]
    rcases hcov x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (DihedralGroup.r (1 : ZMod 4))⁻¹ * .r 0 * .r 1 = .r 0 by decide]; exact e0
    · rw [show (DihedralGroup.r (1 : ZMod 4))⁻¹ * .r 1 * .r 1 = .r 1 by decide]; exact e1
    · rw [show (DihedralGroup.r (1 : ZMod 4))⁻¹ * .r 2 * .r 1 = .r 2 by decide]; exact e2
    · rw [show (DihedralGroup.r (1 : ZMod 4))⁻¹ * .r 3 * .r 1 = .r 3 by decide]; exact e3
    · rw [show (DihedralGroup.r (1 : ZMod 4))⁻¹ * .sr 0 * .r 1 = .sr 2 by decide]; exact f0
    · rw [show (DihedralGroup.r (1 : ZMod 4))⁻¹ * .sr 1 * .r 1 = .sr 3 by decide]; exact f1
    · rw [show (DihedralGroup.r (1 : ZMod 4))⁻¹ * .sr 2 * .r 1 = .sr 0 by decide]; exact f2
    · rw [show (DihedralGroup.r (1 : ZMod 4))⁻¹ * .sr 3 * .r 1 = .sr 1 by decide]; exact f3
  have hT : ∀ {P Q : Prop}, P → Q → (P ↔ Q) := fun hp hq => ⟨fun _ => hq, fun _ => hp⟩
  have hF : ∀ {P Q : Prop}, ¬P → ¬Q → (P ↔ Q) := fun hp hq => ⟨fun h => absurd h hp, fun h => absurd h hq⟩
  have hmul := fun {a b : D8} (ha : a ∈ H) (hb : b ∈ H) => H.mul_mem ha hb
  by_cases hr1 : DihedralGroup.r 1 ∈ H
  · have hr2 : DihedralGroup.r 2 ∈ H := by simpa [show DihedralGroup.r (1 : ZMod 4) * .r 1 = .r 2 by decide] using hmul hr1 hr1
    have hr3 : DihedralGroup.r 3 ∈ H := by simpa [show DihedralGroup.r (2 : ZMod 4) * .r 1 = .r 3 by decide] using hmul hr2 hr1
    by_cases hs : DihedralGroup.sr 0 ∈ H ∨ DihedralGroup.sr 1 ∈ H ∨ DihedralGroup.sr 2 ∈ H ∨ DihedralGroup.sr 3 ∈ H
    · have hs0 : DihedralGroup.sr 0 ∈ H := by
        rcases hs with h | h | h | h
        · exact h
        · simpa [show DihedralGroup.r (1 : ZMod 4) * .sr 1 = .sr 0 by decide] using hmul hr1 h
        · simpa [show DihedralGroup.r (2 : ZMod 4) * .sr 2 = .sr 0 by decide] using hmul hr2 h
        · simpa [show DihedralGroup.r (3 : ZMod 4) * .sr 3 = .sr 0 by decide] using hmul hr3 h
      have hs1 : DihedralGroup.sr 1 ∈ H := by simpa [show DihedralGroup.r (3 : ZMod 4) * .sr 0 = .sr 1 by decide] using hmul hr3 hs0
      have hs2 : DihedralGroup.sr 2 ∈ H := by simpa [show DihedralGroup.r (2 : ZMod 4) * .sr 0 = .sr 2 by decide] using hmul hr2 hs0
      have hs3 : DihedralGroup.sr 3 ∈ H := by simpa [show DihedralGroup.r (1 : ZMod 4) * .sr 0 = .sr 3 by decide] using hmul hr1 hs0
      exact ⟨9, by decide, 1, hchk1 9 (hT h1 (by decide)) (hT hr1 (by decide)) (hT hr2 (by decide)) (hT hr3 (by decide))
        (hT hs0 (by decide)) (hT hs1 (by decide)) (hT hs2 (by decide)) (hT hs3 (by decide))⟩
    · push Not at hs
      exact ⟨4, by decide, 1, hchk1 4 (hT h1 (by decide)) (hT hr1 (by decide)) (hT hr2 (by decide)) (hT hr3 (by decide))
        (hF hs.1 (by decide)) (hF hs.2.1 (by decide)) (hF hs.2.2.1 (by decide)) (hF hs.2.2.2 (by decide))⟩
  · have hr3 : DihedralGroup.r 3 ∉ H := fun h => hr1 (by simpa [show (DihedralGroup.r (3 : ZMod 4))⁻¹ = .r 1 by decide] using H.inv_mem h)
    by_cases hr2 : DihedralGroup.r 2 ∈ H
    · by_cases hs02 : DihedralGroup.sr 0 ∈ H ∨ DihedralGroup.sr 2 ∈ H
      · have hs0 : DihedralGroup.sr 0 ∈ H := hs02.elim id fun h => by
          simpa [show DihedralGroup.r (2 : ZMod 4) * .sr 2 = .sr 0 by decide] using hmul hr2 h
        have hs2 : DihedralGroup.sr 2 ∈ H := by simpa [show DihedralGroup.r (2 : ZMod 4) * .sr 0 = .sr 2 by decide] using hmul hr2 hs0
        have hs1 : DihedralGroup.sr 1 ∉ H := fun h => hr1 (by simpa [show DihedralGroup.sr (0 : ZMod 4) * .sr 1 = .r 1 by decide] using hmul hs0 h)
        have hs3 : DihedralGroup.sr 3 ∉ H := fun h => hr3 (by simpa [show DihedralGroup.sr (0 : ZMod 4) * .sr 3 = .r 3 by decide] using hmul hs0 h)
        exact ⟨5, by decide, 1, hchk1 5 (hT h1 (by decide)) (hF hr1 (by decide)) (hT hr2 (by decide)) (hF hr3 (by decide))
          (hT hs0 (by decide)) (hF hs1 (by decide)) (hT hs2 (by decide)) (hF hs3 (by decide))⟩
      · push Not at hs02
        by_cases hs13 : DihedralGroup.sr 1 ∈ H ∨ DihedralGroup.sr 3 ∈ H
        · have hs1 : DihedralGroup.sr 1 ∈ H := hs13.elim id fun h => by
            simpa [show DihedralGroup.r (2 : ZMod 4) * .sr 3 = .sr 1 by decide] using hmul hr2 h
          have hs3 : DihedralGroup.sr 3 ∈ H := by simpa [show DihedralGroup.r (2 : ZMod 4) * .sr 1 = .sr 3 by decide] using hmul hr2 hs1
          exact ⟨7, by decide, 1, hchk1 7 (hT h1 (by decide)) (hF hr1 (by decide)) (hT hr2 (by decide)) (hF hr3 (by decide))
            (hF hs02.1 (by decide)) (hT hs1 (by decide)) (hF hs02.2 (by decide)) (hT hs3 (by decide))⟩
        · push Not at hs13
          exact ⟨1, by decide, 1, hchk1 1 (hT h1 (by decide)) (hF hr1 (by decide)) (hT hr2 (by decide)) (hF hr3 (by decide))
            (hF hs02.1 (by decide)) (hF hs13.1 (by decide)) (hF hs02.2 (by decide)) (hF hs13.2 (by decide))⟩
    · by_cases hs0 : DihedralGroup.sr 0 ∈ H
      · have hs1 : DihedralGroup.sr 1 ∉ H := fun h => hr1 (by simpa [show DihedralGroup.sr (0 : ZMod 4) * .sr 1 = .r 1 by decide] using hmul hs0 h)
        have hs2 : DihedralGroup.sr 2 ∉ H := fun h => hr2 (by simpa [show DihedralGroup.sr (0 : ZMod 4) * .sr 2 = .r 2 by decide] using hmul hs0 h)
        have hs3 : DihedralGroup.sr 3 ∉ H := fun h => hr3 (by simpa [show DihedralGroup.sr (0 : ZMod 4) * .sr 3 = .r 3 by decide] using hmul hs0 h)
        exact ⟨2, by decide, 1, hchk1 2 (hT h1 (by decide)) (hF hr1 (by decide)) (hF hr2 (by decide)) (hF hr3 (by decide))
          (hT hs0 (by decide)) (hF hs1 (by decide)) (hF hs2 (by decide)) (hF hs3 (by decide))⟩
      · by_cases hs2 : DihedralGroup.sr 2 ∈ H
        · have hs1 : DihedralGroup.sr 1 ∉ H := fun h => hr3 (by simpa [show DihedralGroup.sr (2 : ZMod 4) * .sr 1 = .r 3 by decide] using hmul hs2 h)
          have hs3 : DihedralGroup.sr 3 ∉ H := fun h => hr1 (by simpa [show DihedralGroup.sr (2 : ZMod 4) * .sr 3 = .r 1 by decide] using hmul hs2 h)
          exact ⟨2, by decide, DihedralGroup.r 1, hchkr 2 (hT h1 (by decide)) (hF hr1 (by decide)) (hF hr2 (by decide)) (hF hr3 (by decide))
            (hT hs2 (by decide)) (hF hs3 (by decide)) (hF hs0 (by decide)) (hF hs1 (by decide))⟩
        · by_cases hs1 : DihedralGroup.sr 1 ∈ H
          · have hs3 : DihedralGroup.sr 3 ∉ H := fun h => hr2 (by simpa [show DihedralGroup.sr (1 : ZMod 4) * .sr 3 = .r 2 by decide] using hmul hs1 h)
            exact ⟨3, by decide, 1, hchk1 3 (hT h1 (by decide)) (hF hr1 (by decide)) (hF hr2 (by decide)) (hF hr3 (by decide))
              (hF hs0 (by decide)) (hT hs1 (by decide)) (hF hs2 (by decide)) (hF hs3 (by decide))⟩
          · by_cases hs3 : DihedralGroup.sr 3 ∈ H
            · exact ⟨3, by decide, DihedralGroup.r 1, hchkr 3 (hT h1 (by decide)) (hF hr1 (by decide)) (hF hr2 (by decide)) (hF hr3 (by decide))
                (hF hs2 (by decide)) (hT hs3 (by decide)) (hF hs0 (by decide)) (hF hs1 (by decide))⟩
            · exact ⟨0, by decide, 1, hchk1 0 (hT h1 (by decide)) (hF hr1 (by decide)) (hF hr2 (by decide)) (hF hr3 (by decide))
                (hF hs0 (by decide)) (hF hs1 (by decide)) (hF hs2 (by decide)) (hF hs3 (by decide))⟩

private def transportCocycle {G : Type*} [Group G] (p : OstrikPair G) {H₀ : Subgroup G}
    (g : G) (hH : conjSubgroup g p.H = H₀) : Cocycle2Mult H₀ where
  val a b := p.ψ.val ⟨g⁻¹ * a.1 * g, mem_of_conjSubgroup_eq hH a.2⟩ ⟨g⁻¹ * b.1 * g, mem_of_conjSubgroup_eq hH b.2⟩
  isCocycle :=
    { unit := fun _ _ => p.ψ.isCocycle.unit _ _
      norm_left := fun a => by
        have h1 : (⟨g⁻¹ * (1 : H₀).1 * g, mem_of_conjSubgroup_eq hH (1 : H₀).2⟩ : p.H) = 1 := Subtype.ext (by simp)
        rw [h1]; exact p.ψ.isCocycle.norm_left _
      norm_right := fun a => by
        have h1 : (⟨g⁻¹ * (1 : H₀).1 * g, mem_of_conjSubgroup_eq hH (1 : H₀).2⟩ : p.H) = 1 := Subtype.ext (by simp)
        rw [h1]; exact p.ψ.isCocycle.norm_right _
      cocycle := fun a b c => by
        have hm : ∀ u v : H₀,
            (⟨g⁻¹ * (u * v).1 * g, mem_of_conjSubgroup_eq hH (u * v).2⟩ : p.H) =
            ⟨g⁻¹ * u.1 * g, mem_of_conjSubgroup_eq hH u.2⟩ *
            ⟨g⁻¹ * v.1 * g, mem_of_conjSubgroup_eq hH v.2⟩ := fun u v =>
          Subtype.ext (by change g⁻¹ * (u.1 * v.1) * g = (g⁻¹ * u.1 * g) * (g⁻¹ * v.1 * g); group)
        rw [hm a b, hm b c]; exact p.ψ.isCocycle.cocycle _ _ _ }

/-- Complete 11-element classification of `SimpleTwoRep D8`. -/
theorem d8Simple_bijective : Function.Bijective d8Simple := by
  have hv4s := v4_h2_dichotomy
    (a := (⟨DihedralGroup.sr 0, by decide⟩ : d8Sub 5)) (b := (⟨DihedralGroup.r 2, by decide⟩ : d8Sub 5))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun x => by rcases x with ⟨v, hv⟩; revert v hv; decide)
    (Cocycle2Mult.pullback (d8Sub 5).subtype psiD8)
    (by simpa [Cocycle2Mult.pullback, Subgroup.coe_subtype] using psiD8_conj_comm_ratio 1 0)
  have hv4rs := v4_h2_dichotomy
    (a := (⟨DihedralGroup.sr 1, by decide⟩ : d8Sub 7)) (b := (⟨DihedralGroup.r 2, by decide⟩ : d8Sub 7))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun x => by rcases x with ⟨v, hv⟩; revert v hv; decide)
    (Cocycle2Mult.pullback (d8Sub 7).subtype psiD8)
    (by simpa [Cocycle2Mult.pullback, Subgroup.coe_subtype] using psiD8_conj_comm_ratio 1 1)
  have hconj_disj : ∀ (i j : Fin 11) (g : D8),
      (∀ x : D8, g⁻¹ * x * g ∈ SymTFTD8.davydovSubgroup i ↔ x ∈ SymTFTD8.davydovSubgroup j) →
      i = j ∨ (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) ∨ (i = 7 ∧ j = 8) ∨ (i = 8 ∧ j = 7) ∨
        (i = 9 ∧ j = 10) ∨ (i = 10 ∧ j = 9) := by decide
  have hpairH : ∀ k : Fin 11, (d8Pair k).H = d8Sub k := fun k => by fin_cases k <;> rfl
  refine ⟨fun i j hij => ?_, fun s => Quotient.inductionOn s fun p => ?_⟩
  · rcases Quotient.exact hij with ⟨g, hH, ε, hε, heq⟩
    have hiff : ∀ x : D8, g⁻¹ * x * g ∈ SymTFTD8.davydovSubgroup i ↔ x ∈ SymTFTD8.davydovSubgroup j := fun x => by
      have h0 : x ∈ conjSubgroup g (d8Pair i).H ↔ x ∈ (d8Pair j).H := by rw [hH]
      rw [hpairH i, hpairH j, mem_conjSubgroup_iff, mem_subgroupOfFinset, mem_subgroupOfFinset] at h0; exact h0
    rcases hconj_disj i j g hiff with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exfalso; have hcomm := comm_ratio_eq_of_cohomologous ⟨ε, hε, heq⟩ (show (⟨DihedralGroup.sr 0, by decide⟩ : d8Sub 6) * ⟨DihedralGroup.r 2, by decide⟩ = ⟨DihedralGroup.r 2, by decide⟩ * ⟨DihedralGroup.sr 0, by decide⟩ by decide)
      have hr := psiD8_conj_comm_ratio 1 0; simp only [inv_one, one_mul, mul_one] at hr
      change (1 : ℂ) * star (1 : ℂ) = psiD8.val (DihedralGroup.sr 0) (DihedralGroup.r 2) * star (psiD8.val (DihedralGroup.r 2) (DihedralGroup.sr 0)) at hcomm
      rw [hr] at hcomm; norm_num at hcomm
    · exfalso; have hcomm := comm_ratio_eq_of_cohomologous ⟨ε, hε, heq⟩ (show (⟨DihedralGroup.sr 0, by decide⟩ : d8Sub 5) * ⟨DihedralGroup.r 2, by decide⟩ = ⟨DihedralGroup.r 2, by decide⟩ * ⟨DihedralGroup.sr 0, by decide⟩ by decide)
      change psiD8.val (g⁻¹ * DihedralGroup.sr 0 * g) (g⁻¹ * DihedralGroup.r 2 * g) * star (psiD8.val (g⁻¹ * DihedralGroup.r 2 * g) (g⁻¹ * DihedralGroup.sr 0 * g)) = (1 : ℂ) * star (1 : ℂ) at hcomm
      rw [psiD8_conj_comm_ratio g 0] at hcomm; norm_num at hcomm
    · exfalso; have hcomm := comm_ratio_eq_of_cohomologous ⟨ε, hε, heq⟩ (show (⟨DihedralGroup.sr 1, by decide⟩ : d8Sub 8) * ⟨DihedralGroup.r 2, by decide⟩ = ⟨DihedralGroup.r 2, by decide⟩ * ⟨DihedralGroup.sr 1, by decide⟩ by decide)
      have hr := psiD8_conj_comm_ratio 1 1; simp only [inv_one, one_mul, mul_one] at hr
      change (1 : ℂ) * star (1 : ℂ) = psiD8.val (DihedralGroup.sr 1) (DihedralGroup.r 2) * star (psiD8.val (DihedralGroup.r 2) (DihedralGroup.sr 1)) at hcomm
      rw [hr] at hcomm; norm_num at hcomm
    · exfalso; have hcomm := comm_ratio_eq_of_cohomologous ⟨ε, hε, heq⟩ (show (⟨DihedralGroup.sr 1, by decide⟩ : d8Sub 7) * ⟨DihedralGroup.r 2, by decide⟩ = ⟨DihedralGroup.r 2, by decide⟩ * ⟨DihedralGroup.sr 1, by decide⟩ by decide)
      change psiD8.val (g⁻¹ * DihedralGroup.sr 1 * g) (g⁻¹ * DihedralGroup.r 2 * g) * star (psiD8.val (g⁻¹ * DihedralGroup.r 2 * g) (g⁻¹ * DihedralGroup.sr 1 * g)) = (1 : ℂ) * star (1 : ℂ) at hcomm
      rw [psiD8_conj_comm_ratio g 1] at hcomm; norm_num at hcomm
    · exfalso; have hcomm := comm_ratio_eq_of_cohomologous ⟨ε, hε, heq⟩ (show (⟨DihedralGroup.sr 0, by decide⟩ : d8Sub 10) * ⟨DihedralGroup.r 2, by decide⟩ = ⟨DihedralGroup.r 2, by decide⟩ * ⟨DihedralGroup.sr 0, by decide⟩ by decide)
      have hr := psiD8_conj_comm_ratio 1 0; simp only [inv_one, one_mul, mul_one] at hr
      change (1 : ℂ) * star (1 : ℂ) = psiD8.val (DihedralGroup.sr 0) (DihedralGroup.r 2) * star (psiD8.val (DihedralGroup.r 2) (DihedralGroup.sr 0)) at hcomm
      rw [hr] at hcomm; norm_num at hcomm
    · exfalso; have hcomm := comm_ratio_eq_of_cohomologous ⟨ε, hε, heq⟩ (show (⟨DihedralGroup.sr 0, by decide⟩ : d8Sub 9) * ⟨DihedralGroup.r 2, by decide⟩ = ⟨DihedralGroup.r 2, by decide⟩ * ⟨DihedralGroup.sr 0, by decide⟩ by decide)
      change psiD8.val (g⁻¹ * DihedralGroup.sr 0 * g) (g⁻¹ * DihedralGroup.r 2 * g) * star (psiD8.val (g⁻¹ * DihedralGroup.r 2 * g) (g⁻¹ * DihedralGroup.sr 0 * g)) = (1 : ℂ) * star (1 : ℂ) at hcomm
      rw [psiD8_conj_comm_ratio g 0] at hcomm; norm_num at hcomm
  · rcases d8_subgroup_conj p.H with ⟨i, hi, g, hH⟩
    have htr : ∀ (i₀ : Fin 11) (a₀ : D8) (ha₀ : a₀ ∈ d8Sub i₀) (n : ℕ) (hn : Fintype.card (d8Sub i₀) = n)
        (hcov : ∀ y ∈ d8Sub i₀, ∃ k : Fin n, a₀ ^ k.val = y),
        conjSubgroup g p.H = d8Sub i₀ → d8Pair i₀ = ⟨d8Sub i₀, 1⟩ → ∃ k, d8Simple k = ⟦p⟧ :=
      fun i₀ a₀ ha₀ n hn hcov hH₀ hp₀ => by
        classical
        have hcob := coboundary_of_conj_cyclic p.H (d8Sub i₀) g hH₀ a₀ ha₀ n hn hcov p.ψ
        have heq' : OstrikEquiv p (d8Pair i₀) := by rw [hp₀]; exact ostrikEquiv_triv_of_coboundary p g hH₀ hcob
        exact ⟨i₀, (Quotient.sound heq').symm⟩
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 9 := by simpa using hi
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact htr 0 1 (by decide) 1 (by rw [card_subgroupOfFinset]; decide) (by intro y hy; revert y hy; decide) hH rfl
    · exact htr 1 (DihedralGroup.r 2) (by decide) 2 (by rw [card_subgroupOfFinset]; decide) (by intro y hy; revert y hy; decide) hH rfl
    · exact htr 2 (DihedralGroup.sr 0) (by decide) 2 (by rw [card_subgroupOfFinset]; decide) (by intro y hy; revert y hy; decide) hH rfl
    · exact htr 3 (DihedralGroup.sr 1) (by decide) 2 (by rw [card_subgroupOfFinset]; decide) (by intro y hy; revert y hy; decide) hH rfl
    · exact htr 4 (DihedralGroup.r 1) (by decide) 4 (by rw [card_subgroupOfFinset]; decide) (by intro y hy; revert y hy; decide) hH rfl
    · let ψc : Cocycle2Mult (d8Sub 5) := transportCocycle p g hH
      rcases hv4s.1 ψc with h1 | h2
      · exact ⟨5, (Quotient.sound (show OstrikEquiv p (d8Pair 5) from ⟨g, hH, h1⟩)).symm⟩
      · exact ⟨6, (Quotient.sound (show OstrikEquiv p (d8Pair 6) from ⟨g, hH, h2⟩)).symm⟩
    · let ψc : Cocycle2Mult (d8Sub 7) := transportCocycle p g hH
      rcases hv4rs.1 ψc with h1 | h2
      · exact ⟨7, (Quotient.sound (show OstrikEquiv p (d8Pair 7) from ⟨g, hH, h1⟩)).symm⟩
      · exact ⟨8, (Quotient.sound (show OstrikEquiv p (d8Pair 8) from ⟨g, hH, h2⟩)).symm⟩
    · let ψc : Cocycle2Mult (d8Sub 9) := transportCocycle p g hH
      let ψG : Cocycle2Mult D8 :=
        ⟨fun a b => ψc.val ⟨a, Finset.mem_univ a⟩ ⟨b, Finset.mem_univ b⟩,
         ⟨fun _ _ => ψc.isCocycle.unit _ _, fun _ => ψc.isCocycle.norm_left _,
          fun _ => ψc.isCocycle.norm_right _, fun _ _ _ => ψc.isCocycle.cocycle _ _ _⟩⟩
      rcases d8_h2_classification.1 ψG with ⟨ε, hε, heq⟩ | ⟨ε, hε, heq⟩
      · exact ⟨9, (Quotient.sound (show OstrikEquiv p (d8Pair 9) from ⟨g, hH,
          fun x => ε x.1, fun x => hε x.1, fun a b => by
            have h0 := heq a.1 b.1
            change ψc.val a b = (1 : ℂ) * (ε a.1 * ε b.1 * star (ε (a.1 * b.1))) at h0; exact h0⟩)).symm⟩
      · exact ⟨10, (Quotient.sound (show OstrikEquiv p (d8Pair 10) from ⟨g, hH,
          fun x => ε x.1, fun x => hε x.1, fun a b => by
            have h0 := heq a.1 b.1
            change ψc.val a b = psiD8.val a.1 b.1 * (ε a.1 * ε b.1 * star (ε (a.1 * b.1))) at h0; exact h0⟩)).symm⟩

/-- Exact canonical 11-element bijection between `SimpleTwoRep D8` and the 11 Davydov Lagrangian
boundaries of `Z(Vec_{D₈}) = 𝒟(D₈)`. -/
noncomputable def twoRepD8_equiv_symTFTD8_lagrangian :
    SimpleTwoRep D8 ≃ {n : SymTFTD8.D8Anyon → ℕ // SymTFTD8.IsLagrangianVector n} :=
  (Equiv.ofBijective d8Simple d8Simple_bijective).symm.trans
    (Equiv.ofBijective (fun i => ⟨SymTFTD8.lagrangianFamily i, SymTFTD8.lagrangianFamily_isLagrangian i⟩)
      ⟨fun _ _ h => SymTFTD8.lagrangian_eleven_distinct (congrArg Subtype.val h),
       fun ⟨n, hn⟩ => by rcases (SymTFTD8.isLagrangianVector_iff n).mp hn with ⟨i, rfl⟩; exact ⟨i, rfl⟩⟩)

/-- Key non-invertible 2-fusion, invertible `ℤ₂` SPT squaring, SPT twisting on `V₄`, and SPT
absorption on `ℤ₄` inside `TwoRepK0 D8`. -/
theorem twoRepD8_fusion_and_spt :
    d8K0 9 = 1 ∧ d8K0 10 * d8K0 10 = 1 ∧
    d8K0 10 * d8K0 5 = d8K0 6 ∧ d8K0 10 * d8K0 7 = d8K0 8 ∧
    d8K0 10 * d8K0 4 = d8K0 4 := by
  have h9top : d8Sub 9 = ⊤ := by ext x; simp [mem_subgroupOfFinset, SymTFTD8.davydovSubgroup, SymTFTD8.subD8]
  have h10top : d8Sub 10 = ⊤ := h9top
  have h1 : d8K0 9 = 1 := by
    rw [d8K0, ← TwoRepK0.ofSimple_topSimple_one]; congr 1
    change Quotient.mk (ostrikSetoid D8) (d8Pair 9) = Quotient.mk (ostrikSetoid D8) ⟨⊤, Cocycle2Mult.pullback (Subgroup.subtype ⊤) 1⟩
    exact Quotient.sound ⟨1, by ext x; simp [d8Pair, mem_conjSubgroup_iff, h9top], fun _ => 1, fun _ => by simp,
      fun _ _ => by change (1 : ℂ) = (1 : ℂ) * coboundary2Mult (fun _ => 1) _ _; simp [coboundary2Mult]⟩
  have h10_eq : d8K0 10 = TwoRepK0.ofSimple (TwoRepK0.topSimple (Quotient.mk (cocycle2Setoid D8) psiD8)) := by
    rw [d8K0]; congr 1
    change Quotient.mk (ostrikSetoid D8) (d8Pair 10) = Quotient.mk (ostrikSetoid D8) ⟨⊤, Cocycle2Mult.pullback (Subgroup.subtype ⊤) psiD8⟩
    exact Quotient.sound ⟨1, by ext x; simp [d8Pair, mem_conjSubgroup_iff, h10top], fun _ => 1, fun _ => by simp,
      fun a b => by change psiD8.val _ _ = psiD8.val a.1 b.1 * coboundary2Mult (fun _ => 1) a b; simp [coboundary2Mult]⟩
  have hSPT2 : d8K0 10 * d8K0 10 = 1 := by
    rw [h10_eq, TwoRepK0.ofSimple_topSimple_mul, ← TwoRepK0.ofSimple_topSimple_one]; congr 2; apply Quotient.sound
    exact ⟨fun z => Complex.I ^ (d8Rot z).val, fun _ => by simp, fun x y => by
      change (if d8Ref x then Complex.I ^ (d8Rot y).val else 1) * (if d8Ref x then Complex.I ^ (d8Rot y).val else 1) =
        1 * coboundary2Mult (fun z => Complex.I ^ (d8Rot z).val) x y
      rw [one_mul, d8_coboundary_I]; split_ifs
      · rw [← mul_pow, ← pow_two, Complex.I_sq]
      · ring⟩
  have h10_mul_triv : ∀ (i : Fin 11) (j : Fin 11), (d8Pair i).ψ = 1 → (d8Pair j).H = (d8Pair i).H →
      (d8Pair j).ψ = Cocycle2Mult.pullback (d8Pair j).H.subtype psiD8 → d8K0 10 * d8K0 i = d8K0 j := fun i j hψi hHij hψj => by
    rw [d8K0, d8K0, d8Simple, d8Simple, mackey_mul_of_reps (d8Pair 10) (d8Pair i) (fun _ : Unit => (1 : D8))
      (fun g => ⟨(), g, by dsimp [d8Pair]; exact h10top ▸ trivial, 1, (d8Pair i).H.one_mem, by simp⟩) (fun _ _ h => absurd rfl h)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul]; congr 1
    exact Quotient.sound (show OstrikEquiv (TwoRepK0.mackeyPair (d8Pair 10) (d8Pair i) 1) (d8Pair j) from
      ⟨1, by ext x; simp only [TwoRepK0.mackeyPair, mem_conjSubgroup_iff, Subgroup.mem_inf, inv_one, one_mul, mul_one,
          show (d8Pair 10).H = ⊤ from h10top, Subgroup.mem_top, true_and, hHij], fun _ => 1, fun _ => by simp,
       fun a b => by
         change psiD8.val _ _ * (d8Pair i).ψ.val _ _ = (d8Pair j).ψ.val a b * coboundary2Mult (fun _ => 1) a b
         simp only [hψi, hψj, Cocycle2Mult.pullback, Subgroup.coe_subtype,
           inv_one, one_mul, mul_one, coboundary2Mult, star_one]
         change psiD8.val a.1 b.1 * (1 : ℂ) = psiD8.val a.1 b.1; exact mul_one _⟩)
  have h10_4 : d8K0 10 * d8K0 4 = d8K0 4 := by
    classical
    rw [d8K0, d8K0, d8Simple, d8Simple, mackey_mul_of_reps (d8Pair 10) (d8Pair 4) (fun _ : Unit => (1 : D8))
      (fun g => ⟨(), g, by dsimp [d8Pair]; exact h10top ▸ trivial, 1, (d8Pair 4).H.one_mem, by simp⟩) (fun _ _ h => absurd rfl h)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul]; congr 1; apply Quotient.sound
    have hH : conjSubgroup (1 : D8) (TwoRepK0.mackeyPair (d8Pair 10) (d8Pair 4) 1).H = d8Sub 4 := by
      ext x; simp only [TwoRepK0.mackeyPair, mem_conjSubgroup_iff, Subgroup.mem_inf, inv_one, one_mul, mul_one,
        show (d8Pair 10).H = ⊤ from h10top, Subgroup.mem_top, true_and]; rfl
    exact ostrikEquiv_triv_of_coboundary _ 1 hH
      (coboundary_of_conj_cyclic _ (d8Sub 4) 1 hH (DihedralGroup.r 1) (by decide) 4
        (by rw [card_subgroupOfFinset]; decide) (by intro y hy; revert y hy; decide) _)
  exact ⟨h1, hSPT2, h10_mul_triv 5 6 rfl rfl rfl, h10_mul_triv 7 8 rfl rfl rfl, h10_4⟩

end EverythingIsALie.GeneralizedSymmetries.TwoRepG
