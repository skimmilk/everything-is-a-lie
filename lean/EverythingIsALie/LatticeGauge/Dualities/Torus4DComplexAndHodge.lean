/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# 4D Cellular Cochain Complex and Hodge-Star Duality on Periodic 4-Tori

Formalizes the cellular cochain complex over `ZMod 2` on an arbitrary periodic 4-torus
`T⁴(L₀, L₁, L₂, L₃)` (`L : Fin 4 → ℕ`, with `∀ μ, NeZero (L μ)`, in particular `∀ μ, 2 ≤ L μ`):

1. Vertices `C⁰`, edges `C¹`, plaquettes `C²`, 3-cubes `C³`, and 4-cells `C⁴` indexed by
   direction subsets `I : Finset (Fin 4)` of cardinality `k` and vertices `x : ∀ μ, ZMod (L μ)`.
2. Cellular coboundary maps `d₀, d₁, d₂, d₃` satisfying `d₁ ∘ d₀ = 0`, `d₂ ∘ d₁ = 0`,
   `d₃ ∘ d₂ = 0`, together with their exact transposes `d₀ᵀ, d₁ᵀ, d₂ᵀ, d₃ᵀ` under the standard
   `ZMod 2` dot product.
3. Exact Hodge-star / Poincaré duality linear equivalences `hodge04 : C⁰ ≃ₗ C⁴`,
   `hodge13 : C¹ ≃ₗ C³`, `hodge22 : C² ≃ₗ C²` intertwining `d_{3-k}` with `d_kᵀ`, and
   giving an explicit isomorphism `ker(d₁ᵀ) ≃ₗ ker(d₂)` between closed 2-surfaces and
   flat 2-cocycles.
-/

namespace EverythingIsALie.LatticeGauge.WegnerDuality4D

open scoped BigOperators

/-! ### 1. Periodic 4-Torus Geometry and Cellular Cochains -/

/-- A vertex of the periodic 4-torus `T⁴(L₀, L₁, L₂, L₃)`. -/
abbrev Vertex (L : Fin 4 → ℕ) := ∀ μ : Fin 4, ZMod (L μ)

/-- Every periodic torus with side lengths `L μ ≥ 2` has nonzero moduli `NeZero (L μ)`. -/
theorem neZero_of_two_le {L : Fin 4 → ℕ} (hL : ∀ μ, 2 ≤ L μ) : ∀ μ, NeZero (L μ) :=
  fun μ => ⟨by have := hL μ; omega⟩

/-- A `k`-dimensional coordinate direction subset of `Fin 4`. -/
abbrev Dir (k : ℕ) := { I : Finset (Fin 4) // I.card = k }

/-- A `k`-cell of `T⁴(L)` is a direction subset of size `k` anchored at a vertex. -/
abbrev Cell (L : Fin 4 → ℕ) (k : ℕ) := Dir k × Vertex L

/-- `ZMod 2`-valued `k`-cochains on `T⁴(L)`. -/
abbrev Cochain (L : Fin 4 → ℕ) (k : ℕ) := Cell L k → ZMod 2

abbrev C0 (L : Fin 4 → ℕ) := Cochain L 0
abbrev C1 (L : Fin 4 → ℕ) := Cochain L 1
abbrev C2 (L : Fin 4 → ℕ) := Cochain L 2
abbrev C3 (L : Fin 4 → ℕ) := Cochain L 3
abbrev C4 (L : Fin 4 → ℕ) := Cochain L 4

/-- Total graded `ZMod 2` cochain space on `T⁴(L)` (all cell dimensions simultaneously). -/
abbrev TotalCochain (L : Fin 4 → ℕ) := (Finset (Fin 4) × Vertex L) → ZMod 2

/-- Unit lattice translation vector `e_μ` along coordinate axis `μ : Fin 4`. -/
def stepVec (L : Fin 4 → ℕ) (μ : Fin 4) : Vertex L := Pi.single μ 1

lemma card_dir (k : ℕ) : Fintype.card (Dir k) = Nat.choose 4 k := by
  have h : Fintype.card (Dir k) = (Finset.powersetCard k (Finset.univ : Finset (Fin 4))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun I => ⟨I.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.2⟩⟩
        invFun := fun I => ⟨I.1, (Finset.mem_powersetCard.mp I.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_dir_0 : Fintype.card (Dir 0) = 1 := by rw [card_dir]; decide
lemma card_dir_1 : Fintype.card (Dir 1) = 4 := by rw [card_dir]; decide
lemma card_dir_2 : Fintype.card (Dir 2) = 6 := by rw [card_dir]; decide
lemma card_dir_3 : Fintype.card (Dir 3) = 4 := by rw [card_dir]; decide
lemma card_dir_4 : Fintype.card (Dir 4) = 1 := by rw [card_dir]; decide

lemma card_cell (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (k : ℕ) :
    Fintype.card (Cell L k) = Nat.choose 4 k * Fintype.card (Vertex L) := by
  rw [Fintype.card_prod, card_dir]

lemma card_cell_2_eq (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card (Cell L 2) = 2 * (3 * Fintype.card (Vertex L)) := by
  rw [card_cell]
  have h6 : Nat.choose 4 2 = 6 := by decide
  rw [h6]; ring

lemma card_vertex (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card (Vertex L) = ∏ μ : Fin 4, L μ := by
  simp [Vertex, ZMod.card]

/-- Complement of a `k`-direction subset in `Fin 4`, of cardinality `l` when `k + l = 4`. -/
def dirCompl {k l : ℕ} (hkl : k + l = 4) (I : Dir k) : Dir l :=
  ⟨I.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, I.2]; omega⟩

/-- Complement of a 2-direction subset in `Fin 4`. -/
def dirCompl2 (I : Dir 2) : Dir 2 := dirCompl rfl I

lemma dirCompl_dirCompl {k l : ℕ} (hkl : k + l = 4) (I : Dir k) :
    dirCompl (by omega : l + k = 4) (dirCompl hkl I) = I := by
  ext; simp [dirCompl]

lemma dirCompl2_involutive (I : Dir 2) : dirCompl2 (dirCompl2 I) = I :=
  dirCompl_dirCompl rfl I

lemma dirCompl2_ne_self (I : Dir 2) : dirCompl2 I ≠ I := by
  intro h
  have h1 : I.1ᶜ = I.1 := congrArg Subtype.val h
  have h2 : (0 : Fin 4) ∈ I.1 ↔ (0 : Fin 4) ∈ I.1ᶜ := by rw [h1]
  simp at h2

/-- Pointwise self-cancellation in `ZMod 2`-valued function spaces. -/
lemma z2fun_add_self {α : Type*} (f : α → ZMod 2) : f + f = 0 :=
  funext fun _ => CharTwo.add_self_eq_zero _

/-- Pointwise subtraction equals addition in `ZMod 2`-valued function spaces. -/
lemma z2fun_sub_eq_add {α : Type*} (f g : α → ZMod 2) : f - g = f + g :=
  funext fun _ => CharTwo.sub_eq_add _ _

private lemma sum_eq_zero_of_involution_finset {α : Type*} [DecidableEq α]
    (σ : α → α) (hσ : ∀ a, σ (σ a) = a) (f : α → ZMod 2)
    (hf : ∀ a, f (σ a) = f a) (hfix : ∀ a, σ a = a → f a = 0) :
    ∀ s : Finset α, (∀ a ∈ s, σ a ∈ s) → ∑ a ∈ s, f a = 0 := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs
    by_cases he : s = ∅
    · simp [he]
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr he
      by_cases hfa : σ a = a
      · have hss : s.erase a ⊂ s := Finset.erase_ssubset ha
        have hcl : ∀ b ∈ s.erase a, σ b ∈ s.erase a := by
          intro b hb
          rw [Finset.mem_erase] at hb ⊢
          exact ⟨fun h => hb.1 (by rw [← hσ b, h, hfa]), hs b hb.2⟩
        rw [← Finset.add_sum_erase s f ha, hfix a hfa, zero_add, ih _ hss hcl]
      · have hσa : σ a ∈ s.erase a := Finset.mem_erase.mpr ⟨hfa, hs a ha⟩
        have hss : (s.erase a).erase (σ a) ⊂ s :=
          (Finset.erase_ssubset hσa).trans (Finset.erase_ssubset ha)
        have hcl : ∀ b ∈ (s.erase a).erase (σ a), σ b ∈ (s.erase a).erase (σ a) := by
          intro b hb
          rw [Finset.mem_erase, Finset.mem_erase] at hb ⊢
          exact ⟨fun h => hb.2.1 (by rw [← hσ b, h, hσ a]),
            fun h => hb.1 (by rw [← hσ b, h]), hs b hb.2.2⟩
        rw [← Finset.add_sum_erase s f ha, ← Finset.add_sum_erase (s.erase a) f hσa,
          ih _ hss hcl, add_zero, hf a, CharTwo.add_self_eq_zero]

private lemma sum_eq_zero_of_involution {α : Type*} [Fintype α] [DecidableEq α]
    (σ : α → α) (hσ : ∀ a, σ (σ a) = a) (f : α → ZMod 2)
    (hf : ∀ a, f (σ a) = f a) (hfix : ∀ a, σ a = a → f a = 0) :
    ∑ a : α, f a = 0 :=
  sum_eq_zero_of_involution_finset σ hσ f hf hfix Finset.univ (fun _ _ => Finset.mem_univ _)

/-! ### 2. Cellular Coboundaries `d₀, d₁, d₂, d₃` and Transposes `d₀ᵀ, d₁ᵀ, d₂ᵀ, d₃ᵀ` -/

lemma card_erase_of_mem {k : ℕ} {J : Finset (Fin 4)} (hJ : J.card = k + 1)
    {μ : Fin 4} (hμ : μ ∈ J) : (J.erase μ).card = k := by
  rw [Finset.card_erase_of_mem hμ, hJ]; omega

lemma card_insert_of_not_mem {k : ℕ} {I : Finset (Fin 4)} (hI : I.card = k)
    {μ : Fin 4} (hμ : μ ∉ I) : (insert μ I).card = k + 1 := by
  rw [Finset.card_insert_of_notMem hμ, hI]

/-- Cellular coboundary `d_k : C^k(T⁴) →ₗ[ZMod 2] C^{k+1}(T⁴)`. -/
def coboundary (L : Fin 4 → ℕ) (k : ℕ) : Cochain L k →ₗ[ZMod 2] Cochain L (k + 1) where
  toFun ω c :=
    ∑ μ : Fin 4,
      if h : μ ∈ c.1.1 then
        ω (⟨c.1.1.erase μ, card_erase_of_mem c.1.2 h⟩, c.2 + stepVec L μ) +
        ω (⟨c.1.1.erase μ, card_erase_of_mem c.1.2 h⟩, c.2)
      else 0
  map_add' ω₁ ω₂ := by
    ext c; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    split_ifs <;> ring
  map_smul' r ω := by
    ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    split_ifs <;> ring

abbrev d0 (L : Fin 4 → ℕ) := coboundary L 0
abbrev d1 (L : Fin 4 → ℕ) := coboundary L 1
abbrev d2 (L : Fin 4 → ℕ) := coboundary L 2
abbrev d3 (L : Fin 4 → ℕ) := coboundary L 3

/-- Exact cochain complex identity `d_{k+1} ∘ d_k = 0` over `ZMod 2` for every degree `k`. -/
theorem coboundary_comp_coboundary (L : Fin 4 → ℕ) (k : ℕ) :
    (coboundary L (k + 1)).comp (coboundary L k) = 0 := by
  ext ω ⟨⟨K, hK⟩, x⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  let F : Fin 4 × Fin 4 → ZMod 2 := fun p =>
    if h : p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 then
      ω (⟨(K.erase p.1).erase p.2,
          card_erase_of_mem (card_erase_of_mem hK h.1)
            (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩)⟩,
        x + stepVec L p.1 + stepVec L p.2) +
      ω (⟨(K.erase p.1).erase p.2,
          card_erase_of_mem (card_erase_of_mem hK h.1)
            (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩)⟩,
        x + stepVec L p.1) +
      ω (⟨(K.erase p.1).erase p.2,
          card_erase_of_mem (card_erase_of_mem hK h.1)
            (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩)⟩,
        x + stepVec L p.2) +
      ω (⟨(K.erase p.1).erase p.2,
          card_erase_of_mem (card_erase_of_mem hK h.1)
            (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩)⟩,
        x)
    else 0
  have hsum : coboundary L (k + 1) (coboundary L k ω) (⟨K, hK⟩, x) = ∑ p : Fin 4 × Fin 4, F p := by
    rw [Fintype.sum_prod_type]
    dsimp only [coboundary, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases hμ : μ ∈ K
    · rw [dif_pos hμ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      by_cases hν : ν ∈ K.erase μ
      · have hcond : μ ∈ K ∧ ν ∈ K ∧ μ ≠ ν :=
          ⟨hμ, (Finset.mem_erase.mp hν).2, (Finset.mem_erase.mp hν).1.symm⟩
        simp only [F]; rw [dif_pos hν, dif_pos hν, dif_pos hcond]; ring
      · have hcond : ¬(μ ∈ K ∧ ν ∈ K ∧ μ ≠ ν) := fun hc =>
          hν (Finset.mem_erase.mpr ⟨hc.2.2.symm, hc.2.1⟩)
        simp only [F]; rw [dif_neg hν, dif_neg hν, dif_neg hcond, add_zero]
    · rw [dif_neg hμ]
      symm
      refine Finset.sum_eq_zero fun ν _ => ?_
      have hcond : ¬(μ ∈ K ∧ ν ∈ K ∧ μ ≠ ν) := fun hc => hμ hc.1
      simp only [F]; rw [dif_neg hcond]
  rw [hsum]
  refine sum_eq_zero_of_involution Prod.swap (fun ⟨_, _⟩ => rfl) F ?_ ?_
  · rintro ⟨μ, ν⟩
    simp only [Prod.swap, F]
    by_cases h : μ ∈ K ∧ ν ∈ K ∧ μ ≠ ν
    · have h' : ν ∈ K ∧ μ ∈ K ∧ ν ≠ μ := ⟨h.2.1, h.1, h.2.2.symm⟩
      rw [dif_pos h', dif_pos h]
      have hsub : (⟨(K.erase ν).erase μ,
          card_erase_of_mem (card_erase_of_mem hK h'.1)
            (Finset.mem_erase.mpr ⟨h'.2.2.symm, h'.2.1⟩)⟩ : Dir k) =
        ⟨(K.erase μ).erase ν,
          card_erase_of_mem (card_erase_of_mem hK h.1)
            (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩)⟩ :=
        Subtype.ext Finset.erase_right_comm
      have hvec : x + stepVec L ν + stepVec L μ = x + stepVec L μ + stepVec L ν := by abel
      rw [hsub, hvec]; ring
    · have h' : ¬(ν ∈ K ∧ μ ∈ K ∧ ν ≠ μ) := fun hc => h ⟨hc.2.1, hc.1, hc.2.2.symm⟩
      rw [dif_neg h', dif_neg h]
  · rintro ⟨μ, ν⟩ h
    have hEq : μ = ν := (Prod.mk.inj h).2
    subst hEq
    simp [F]

theorem d1_comp_d0 (L : Fin 4 → ℕ) : (d1 L).comp (d0 L) = 0 := coboundary_comp_coboundary L 0
theorem d2_comp_d1 (L : Fin 4 → ℕ) : (d2 L).comp (d1 L) = 0 := coboundary_comp_coboundary L 1
theorem d3_comp_d2 (L : Fin 4 → ℕ) : (d3 L).comp (d2 L) = 0 := coboundary_comp_coboundary L 2

/-- Standard `ZMod 2` inner product on `k`-cochains. -/
def dot (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (k : ℕ) (α β : Cochain L k) : ZMod 2 :=
  ∑ c : Cell L k, α c * β c

lemma dot_comm (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (k : ℕ) (α β : Cochain L k) :
    dot L k α β = dot L k β α :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma dot_add_left (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (k : ℕ) (α₁ α₂ β : Cochain L k) :
    dot L k (α₁ + α₂) β = dot L k α₁ β + dot L k α₂ β := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_add_right (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (k : ℕ) (α β₁ β₂ : Cochain L k) :
    dot L k α (β₁ + β₂) = dot L k α β₁ + dot L k α β₂ := by
  simp [dot, mul_add, Finset.sum_add_distrib]

/-- Formal transpose (codifferential) `d_kᵀ : C^{k+1}(T⁴) →ₗ[ZMod 2] C^k(T⁴)`. -/
def coboundaryT (L : Fin 4 → ℕ) (k : ℕ) : Cochain L (k + 1) →ₗ[ZMod 2] Cochain L k where
  toFun β c :=
    ∑ μ : Fin 4,
      if h : μ ∉ c.1.1 then
        β (⟨insert μ c.1.1, card_insert_of_not_mem c.1.2 h⟩, c.2 - stepVec L μ) +
        β (⟨insert μ c.1.1, card_insert_of_not_mem c.1.2 h⟩, c.2)
      else 0
  map_add' β₁ β₂ := by
    ext c; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    split_ifs <;> ring
  map_smul' r β := by
    ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    split_ifs <;> ring

abbrev d0T (L : Fin 4 → ℕ) := coboundaryT L 0
abbrev d1T (L : Fin 4 → ℕ) := coboundaryT L 1
abbrev d2T (L : Fin 4 → ℕ) := coboundaryT L 2
abbrev d3T (L : Fin 4 → ℕ) := coboundaryT L 3

/-- Exact adjointness `⟨d_k α, β⟩ = ⟨α, d_kᵀ β⟩` under the standard `ZMod 2` dot product. -/
theorem dot_coboundary (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (k : ℕ)
    (α : Cochain L k) (β : Cochain L (k + 1)) :
    dot L (k + 1) (coboundary L k α) β = dot L k α (coboundaryT L k β) := by
  unfold dot
  simp only [coboundary, coboundaryT, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Cell L k))]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hL : (∑ J : Dir (k + 1), ∑ x : Vertex L,
      (if h : μ ∈ J.1 then
        α (⟨J.1.erase μ, card_erase_of_mem J.2 h⟩, x + stepVec L μ) +
        α (⟨J.1.erase μ, card_erase_of_mem J.2 h⟩, x) else 0) * β (J, x)) =
    ∑ J : Dir (k + 1), if h : μ ∈ J.1 then
      ∑ x : Vertex L, α (⟨J.1.erase μ, card_erase_of_mem J.2 h⟩, x) *
        (β (J, x - stepVec L μ) + β (J, x)) else 0 := by
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h : μ ∈ J.1
    · rw [dif_pos h]
      simp only [dif_pos h, add_mul, Finset.sum_add_distrib, mul_add]
      congr 1
      refine Fintype.sum_equiv (Equiv.addRight (stepVec L μ)) _ _ fun x => ?_
      simp [add_sub_cancel_right]
    · simp [h]
  have hR : (∑ I : Dir k, ∑ x : Vertex L,
      α (I, x) * (if h : μ ∉ I.1 then
        β (⟨insert μ I.1, card_insert_of_not_mem I.2 h⟩, x - stepVec L μ) +
        β (⟨insert μ I.1, card_insert_of_not_mem I.2 h⟩, x) else 0)) =
    ∑ I : Dir k, if h : μ ∉ I.1 then
      ∑ x : Vertex L, α (I, x) *
        (β (⟨insert μ I.1, card_insert_of_not_mem I.2 h⟩, x - stepVec L μ) +
         β (⟨insert μ I.1, card_insert_of_not_mem I.2 h⟩, x)) else 0 := by
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h : μ ∉ I.1 <;> simp [h]
  rw [hL, hR]
  rw [← Finset.sum_subset (Finset.filter_subset (fun J : Dir (k + 1) => μ ∈ J.1) Finset.univ)
        (fun J _ hJ => by simp at hJ; rw [dif_neg hJ]),
      ← Finset.sum_subset (Finset.filter_subset (fun I : Dir k => μ ∉ I.1) Finset.univ)
        (fun I _ hI => by simp at hI; rw [dif_neg (not_not.mpr hI)])]
  refine Finset.sum_bij (fun J hJ => ⟨J.1.erase μ, card_erase_of_mem J.2 (Finset.mem_filter.mp hJ).2⟩)
    ?_ ?_ ?_ ?_
  · intro J hJ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase μ J.1⟩
  · intro J₁ hJ₁ J₂ hJ₂ hEq
    have h1 := (Finset.mem_filter.mp hJ₁).2
    have h2 := (Finset.mem_filter.mp hJ₂).2
    have hval : J₁.1.erase μ = J₂.1.erase μ := congrArg Subtype.val hEq
    ext1
    rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hval]
  · intro I hI
    have hμ : μ ∉ I.1 := (Finset.mem_filter.mp hI).2
    refine ⟨⟨insert μ I.1, card_insert_of_not_mem I.2 hμ⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self μ I.1⟩, ?_⟩
    exact Subtype.ext (Finset.erase_insert hμ)
  · intro J hJ
    have hμ : μ ∈ J.1 := (Finset.mem_filter.mp hJ).2
    have hnot : μ ∉ J.1.erase μ := Finset.notMem_erase μ J.1
    have hJeq : (⟨insert μ (J.1.erase μ), card_insert_of_not_mem (card_erase_of_mem J.2 hμ) hnot⟩ :
        Dir (k + 1)) = J := Subtype.ext (Finset.insert_erase hμ)
    rw [dif_pos hμ, dif_pos hnot, hJeq]

/-! ### 3. Exact Hodge-Star / Poincaré Duality Bijections -/

/-- Exact Hodge star linear equivalence `★ : C^k(T⁴) ≃ₗ[ZMod 2] C^l(T⁴)` for `k + l = 4`,
mapping `(I, x) ↦ (Iᶜ, -x)`. -/
def hodgeEquiv (L : Fin 4 → ℕ) (k l : ℕ) (hkl : k + l = 4) :
    Cochain L k ≃ₗ[ZMod 2] Cochain L l where
  toFun ω c := ω (dirCompl (by omega) c.1, -c.2)
  invFun η c := η (dirCompl hkl c.1, -c.2)
  left_inv ω := by ext ⟨I, x⟩; simp [dirCompl_dirCompl]
  right_inv η := by ext ⟨I, x⟩; simp [dirCompl_dirCompl]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev hodge04 (L : Fin 4 → ℕ) : C0 L ≃ₗ[ZMod 2] C4 L := hodgeEquiv L 0 4 rfl
abbrev hodge13 (L : Fin 4 → ℕ) : C1 L ≃ₗ[ZMod 2] C3 L := hodgeEquiv L 1 3 rfl
abbrev hodge22 (L : Fin 4 → ℕ) : C2 L ≃ₗ[ZMod 2] C2 L := hodgeEquiv L 2 2 rfl
abbrev hodge31 (L : Fin 4 → ℕ) : C3 L ≃ₗ[ZMod 2] C1 L := hodgeEquiv L 3 1 rfl
abbrev hodge40 (L : Fin 4 → ℕ) : C4 L ≃ₗ[ZMod 2] C0 L := hodgeEquiv L 4 0 rfl

lemma hodge22_involutive (L : Fin 4 → ℕ) (B : C2 L) : hodge22 L (hodge22 L B) = B :=
  (hodge22 L).left_inv B

lemma hodgeEquiv_dot (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {k l : ℕ} (hkl : k + l = 4)
    (α : Cochain L k) (β : Cochain L l) :
    dot L l (hodgeEquiv L k l hkl α) β = dot L k α (hodgeEquiv L l k (by omega) β) := by
  unfold dot
  let e : Cell L l ≃ Cell L k :=
    { toFun := fun c => (dirCompl (by omega : l + k = 4) c.1, -c.2)
      invFun := fun c => (dirCompl hkl c.1, -c.2)
      left_inv := fun ⟨I, x⟩ => by simp [dirCompl_dirCompl]
      right_inv := fun ⟨I, x⟩ => by simp [dirCompl_dirCompl] }
  refine Fintype.sum_equiv e _ _ fun ⟨I, x⟩ => ?_
  simp [e, hodgeEquiv, dirCompl_dirCompl]

lemma hodge22_self_adjoint (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (α β : C2 L) :
    dot L 2 α (hodge22 L β) = dot L 2 (hodge22 L α) β := by
  rw [dot_comm, hodgeEquiv_dot, dot_comm]

lemma hodge22_dot_self_eq_zero (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (B : C2 L) :
    dot L 2 B (hodge22 L B) = 0 := by
  unfold dot
  let σ : Cell L 2 → Cell L 2 := fun c => (dirCompl2 c.1, -c.2)
  refine sum_eq_zero_of_involution σ
    (fun ⟨I, x⟩ => by simp [σ, dirCompl2_involutive])
    (fun c => B c * hodge22 L B c) ?_ ?_
  · rintro ⟨I, x⟩
    simp only [σ, hodge22, hodgeEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      dirCompl2, dirCompl_dirCompl, neg_neg, mul_comm]
  · rintro ⟨I, x⟩ h
    exact absurd (congrArg Prod.fst h) (dirCompl2_ne_self I)

/-- Exact Hodge-star intertwining of `d_l` with `d_kᵀ`:
`d_l (★ β) = ★ (d_kᵀ β)` whenever `(k + 1) + l = 4`. -/
theorem hodgeEquiv_intertwines (L : Fin 4 → ℕ) {k l : ℕ} (hkl : (k + 1) + l = 4)
    (β : Cochain L (k + 1)) :
    coboundary L l (hodgeEquiv L (k + 1) l hkl β) =
      hodgeEquiv L k (l + 1) (by omega) (coboundaryT L k β) := by
  ext ⟨⟨J, hJ⟩, x⟩
  simp only [coboundary, coboundaryT, hodgeEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, dirCompl]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hiff : μ ∈ J ↔ μ ∉ Jᶜ := by simp
  by_cases hμ : μ ∈ J
  · have hμ' : μ ∉ Jᶜ := hiff.mp hμ
    rw [dif_pos hμ, dif_pos hμ']
    have hset : (J.erase μ)ᶜ = insert μ Jᶜ := by
      ext ν; by_cases h : ν = μ <;> simp [h]
    have hcard1 : (J.erase μ)ᶜ.card = k + 1 := by
      rw [Finset.card_compl, Fintype.card_fin, card_erase_of_mem hJ hμ]; omega
    have hcard2 : (insert μ Jᶜ).card = k + 1 :=
      card_insert_of_not_mem (by rw [Finset.card_compl, Fintype.card_fin, hJ]; omega) hμ'
    have hsub : (⟨(J.erase μ)ᶜ, hcard1⟩ : Dir (k + 1)) = ⟨insert μ Jᶜ, hcard2⟩ :=
      Subtype.ext hset
    have hneg : -(x + stepVec L μ) = -x - stepVec L μ := by abel
    rw [hsub, hneg]
  · have hμ' : ¬(μ ∉ Jᶜ) := fun hc => hμ (hiff.mpr hc)
    rw [dif_neg hμ, dif_neg hμ']

theorem d3_hodge13 (L : Fin 4 → ℕ) (β : C1 L) :
    d3 L (hodge13 L β) = hodge04 L (d0T L β) := hodgeEquiv_intertwines L rfl β

theorem d2_hodge22 (L : Fin 4 → ℕ) (β : C2 L) :
    d2 L (hodge22 L β) = hodge13 L (d1T L β) := hodgeEquiv_intertwines L rfl β

theorem d1_hodge31 (L : Fin 4 → ℕ) (β : C3 L) :
    d1 L (hodge31 L β) = hodge22 L (d2T L β) := hodgeEquiv_intertwines L rfl β

theorem d0_hodge40 (L : Fin 4 → ℕ) (β : C4 L) :
    d0 L (hodge40 L β) = hodge31 L (d3T L β) := hodgeEquiv_intertwines L rfl β

/-- Hodge star `★ : C² ≃ₗ C²` restricts to an exact linear equivalence `ker(d₁ᵀ) ≃ₗ ker(d₂)`
between closed 2-surfaces and flat 2-cocycles. -/
def hodge22KerEquiv (L : Fin 4 → ℕ) :
    LinearMap.ker (d1T L) ≃ₗ[ZMod 2] LinearMap.ker (d2 L) where
  toFun S := ⟨hodge22 L S.1, by rw [LinearMap.mem_ker, d2_hodge22, LinearMap.mem_ker.mp S.2, map_zero]⟩
  invFun B := ⟨hodge22 L B.1, by
    rw [LinearMap.mem_ker]
    apply (hodge13 L).injective
    rw [← d2_hodge22, hodge22_involutive, LinearMap.mem_ker.mp B.2, map_zero]⟩
  left_inv S := Subtype.ext (hodge22_involutive L S.1)
  right_inv B := Subtype.ext (hodge22_involutive L B.1)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-! ### 4. 1D Directional Differential, Projection, and Contracting Homotopy -/

private lemma sum_range_telescope {m : ℕ} (f : ZMod m → ZMod 2) :
    ∀ n : ℕ, ∑ j ∈ Finset.range n, (f ((j : ZMod m) + 1) + f (j : ZMod m)) = f (n : ZMod m) + f 0
  | 0 => by simp [CharTwo.add_self_eq_zero]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_telescope f n, Nat.cast_succ]
    calc (f (n : ZMod m) + f 0) + (f ((n : ZMod m) + 1) + f (n : ZMod m))
        = (f (n : ZMod m) + f (n : ZMod m)) + (f ((n : ZMod m) + 1) + f 0) := by ring
      _ = f ((n : ZMod m) + 1) + f 0 := by rw [CharTwo.add_self_eq_zero, zero_add]

private lemma sum_range_zmod {m : ℕ} [NeZero m] (g : ZMod m → ZMod 2) :
    ∑ j ∈ Finset.range m, g (j : ZMod m) = ∑ s : ZMod m, g s := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => g (j : ZMod m))]
  exact Fintype.sum_equiv
    { toFun := fun j => (j.1 : ZMod m)
      invFun := fun s => ⟨s.val, s.val_lt⟩
      left_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.2)
      right_inv := fun s => ZMod.natCast_zmod_val s } _ _ fun _ => rfl

private lemma sum_range_succ_zmod {m : ℕ} [NeZero m] (g : ZMod m → ZMod 2) (t : ZMod m) :
    (∑ j ∈ Finset.range (t + 1).val, g (j : ZMod m)) +
      (∑ j ∈ Finset.range t.val, g (j : ZMod m)) =
    g t + if t = -1 then ∑ s : ZMod m, g s else 0 := by
  have htlt : t.val < m := t.val_lt
  by_cases h : t.val + 1 < m
  · have hval : (t + 1).val = t.val + 1 := by
      have : t + 1 = ((t.val + 1 : ℕ) : ZMod m) := by push_cast; rw [ZMod.natCast_zmod_val]
      rw [this, ZMod.val_natCast_of_lt h]
    have hne : t ≠ -1 := fun heq => by
      have h0 : (t + 1).val = 0 := by rw [heq, neg_add_cancel, ZMod.val_zero]
      omega
    rw [hval, Finset.sum_range_succ, if_neg hne, add_zero, ZMod.natCast_zmod_val]
    calc (∑ j ∈ Finset.range t.val, g (j : ZMod m)) + g t +
          ∑ j ∈ Finset.range t.val, g (j : ZMod m)
        = ((∑ j ∈ Finset.range t.val, g (j : ZMod m)) +
            ∑ j ∈ Finset.range t.val, g (j : ZMod m)) + g t := by ring
      _ = g t := by rw [CharTwo.add_self_eq_zero, zero_add]
  · have hEq : t.val + 1 = m := by omega
    have h0 : t + 1 = 0 := by
      have : t + 1 = ((t.val + 1 : ℕ) : ZMod m) := by push_cast; rw [ZMod.natCast_zmod_val]
      rw [this, hEq, ZMod.natCast_self]
    have ht1 : t = -1 := eq_neg_of_add_eq_zero_left h0
    have hrange : Finset.range m = Finset.range (t.val + 1) := congrArg Finset.range hEq.symm
    rw [h0, ZMod.val_zero, Finset.range_zero, Finset.sum_empty, zero_add, if_pos ht1,
      ← sum_range_zmod, hrange, Finset.sum_range_succ, ZMod.natCast_zmod_val]
    calc ∑ j ∈ Finset.range t.val, g (j : ZMod m)
        = (g t + g t) + ∑ j ∈ Finset.range t.val, g (j : ZMod m) := by
            rw [CharTwo.add_self_eq_zero, zero_add]
      _ = g t + ((∑ j ∈ Finset.range t.val, g (j : ZMod m)) + g t) := by ring

/-- 1D directional differential `∂_μ` on total cochains. -/
def partialDir (L : Fin 4 → ℕ) (μ : Fin 4) : TotalCochain L →ₗ[ZMod 2] TotalCochain L where
  toFun ω c :=
    if μ ∈ c.1 then ω (c.1.erase μ, c.2 + stepVec L μ) + ω (c.1.erase μ, c.2) else 0
  map_add' _ _ := by ext c; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- 1D directional projection `P_μ` onto `μ`-canonical representatives on total cochains. -/
def projDir (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (μ : Fin 4) :
    TotalCochain L →ₗ[ZMod 2] TotalCochain L where
  toFun ω c :=
    if μ ∈ c.1 then
      if c.2 μ = -1 then ∑ t : ZMod (L μ), ω (c.1, Function.update c.2 μ t) else 0
    else ω (c.1, Function.update c.2 μ 0)
  map_add' _ _ := by ext c; simp only [Pi.add_apply]; split_ifs <;> simp [Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp [Finset.mul_sum]

/-- 1D directional contracting homotopy `H_μ` on total cochains. -/
def homotopyDir (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (μ : Fin 4) :
    TotalCochain L →ₗ[ZMod 2] TotalCochain L where
  toFun ω c :=
    if μ ∈ c.1 then 0
    else ∑ j ∈ Finset.range (c.2 μ).val, ω (insert μ c.1, Function.update c.2 μ (j : ZMod (L μ)))
  map_add' _ _ := by ext c; simp only [Pi.add_apply]; split_ifs <;> simp [Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp [Finset.mul_sum]

lemma update_add_stepVec_same (L : Fin 4 → ℕ) (x : Vertex L) (μ : Fin 4) (t : ZMod (L μ)) :
    Function.update (x + stepVec L μ) μ t = Function.update x μ t := by
  ext ν; by_cases h : ν = μ
  · subst h; simp
  · simp [h, stepVec, Pi.single_eq_of_ne]

lemma update_add_stepVec_ne (L : Fin 4 → ℕ) (x : Vertex L) {μ ν : Fin 4} (h : μ ≠ ν)
    (t : ZMod (L μ)) :
    Function.update (x + stepVec L ν) μ t = Function.update x μ t + stepVec L ν := by
  ext α; by_cases h1 : α = μ
  · subst h1; simp [stepVec, Pi.single_eq_of_ne h]
  · simp [h1]

lemma add_stepVec_eq_update (L : Fin 4 → ℕ) (x : Vertex L) (μ : Fin 4) :
    x + stepVec L μ = Function.update x μ (x μ + 1) := by
  ext ν; by_cases h : ν = μ
  · subst h; simp [stepVec]
  · simp [h, stepVec, Pi.single_eq_of_ne]

lemma partialDir_projDir (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (μ : Fin 4) (ω : TotalCochain L) :
    partialDir L μ (projDir L μ ω) = 0 := by
  ext ⟨I, x⟩
  simp only [partialDir, projDir, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  by_cases h : μ ∈ I
  · simp [h, update_add_stepVec_same, CharTwo.add_self_eq_zero]
  · simp [h]

lemma projDir_partialDir (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (μ : Fin 4) (ω : TotalCochain L) :
    projDir L μ (partialDir L μ ω) = 0 := by
  ext ⟨I, x⟩
  simp only [partialDir, projDir, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  by_cases h : μ ∈ I
  · simp only [h, ↓reduceIte]
    split_ifs with hx
    · rw [Finset.sum_add_distrib]
      have hshift : (∑ t : ZMod (L μ), ω (I.erase μ, Function.update x μ t + stepVec L μ)) =
          ∑ t : ZMod (L μ), ω (I.erase μ, Function.update x μ t) :=
        Fintype.sum_equiv (Equiv.addRight (1 : ZMod (L μ))) _ _ fun t => by
          congr 2; rw [add_stepVec_eq_update]; simp
      rw [hshift, CharTwo.add_self_eq_zero]
    · rfl
  · simp [h]

lemma homotopy_1d (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (μ : Fin 4) (ω : TotalCochain L) :
    partialDir L μ (homotopyDir L μ ω) + homotopyDir L μ (partialDir L μ ω) =
      ω + projDir L μ ω := by
  ext ⟨I, x⟩
  simp only [Pi.add_apply, partialDir, homotopyDir, projDir, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : μ ∈ I
  · simp only [h, ↓reduceIte, Finset.notMem_erase, Finset.insert_erase h, add_zero]
    have hcoord : x μ + stepVec L μ μ = x μ + 1 := by simp [stepVec]
    rw [hcoord]; simp_rw [update_add_stepVec_same]
    simpa [Function.update_eq_self] using
      sum_range_succ_zmod (fun t => ω (I, Function.update x μ t)) (x μ)
  · simp only [h, ↓reduceIte, Finset.mem_insert_self, Finset.erase_insert h, zero_add]
    have hstep : ∀ j : ℕ, Function.update x μ (j : ZMod (L μ)) + stepVec L μ =
        Function.update x μ ((j : ZMod (L μ)) + 1) := fun j => by rw [add_stepVec_eq_update]; simp
    simp_rw [hstep]
    have ht := sum_range_telescope (fun t => ω (I, Function.update x μ t)) (x μ).val
    rwa [ZMod.natCast_zmod_val, Function.update_eq_self] at ht

end EverythingIsALie.LatticeGauge.WegnerDuality4D
