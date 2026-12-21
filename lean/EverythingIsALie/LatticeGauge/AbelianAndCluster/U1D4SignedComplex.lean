/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.Dualities.Torus4DComplexAndHodge
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Pi

/-!
# 4D Signed Cellular Cochain Complex, Hodge Laplacian, and Exact Gaussian Spin-Wave Expectation

Constructs the signed cellular cochain complex on periodic 4-tori `T⁴(L)` over any commutative ring
`R` (`ℤ`, `ℝ`, `ℂ`), its 1-form Hodge Laplacian `Δ₁ = d₀ d₀* + d₁* d₁`, and the exact non-compact
4D Gaussian (spin-wave / free lattice photon) Wilson-loop expectation:

1. Signed cellular coboundaries `sd R L k` (`sd_comp_sd : d_{k+1} ∘ d_k = 0`, including magnetic
   monopole current conservation `d₃ ∘ d₂ = 0`) and exact discrete adjoints `sdAdj R L k`
   (`cochainDot_sd_eq_sdAdj`, `sdAdj_comp_sdAdj`).
2. Componentwise decoupling of `Δ₁ = d₀ d₀* + d₁* d₁` (`hodgeLap1_apply`), Dirichlet energy
   `cochainDot_hodgeLap1_eq_sum_diff_sq`, and strict positive definiteness on the zero-mean
   1-form subspace `ZeroMean1 L`.
3. Exact multivariate Gaussian integration (`spinWaveWilsonExpect_eq_exp`):
   `⟨W_{q, J}⟩_SW = exp(-(q² / (2β)) ⟨J, Δ₁⁻¹ J⟩)` via spectral decomposition on `ZeroMean1 L`.
-/

namespace EverythingIsALie.LatticeGauge.U1D4SpinWave

open scoped Real BigOperators
open EverythingIsALie.LatticeGauge.WegnerDuality4D MeasureTheory

noncomputable section

/-! ### 1. Signed Cellular Cochain Complex & Discrete Adjoints on `T⁴(L)` -/

section SignedComplex

/-- `R`-valued `k`-cochains on the periodic 4-torus `T⁴(L)`. -/
abbrev SCochain (R : Type*) (L : Fin 4 → ℕ) (k : ℕ) := Cell L k → R

/-- Orientation sign `(-1)^{#{ν ∈ J : ν < μ}}` for erasing direction `μ` from `J`. -/
def orientSign (μ : Fin 4) (J : Finset (Fin 4)) : ℤ := (-1 : ℤ) ^ (J.filter (· < μ)).card

lemma orientSign_singleton (μ : Fin 4) : orientSign μ {μ} = 1 := by
  unfold orientSign; rw [show ({μ} : Finset (Fin 4)).filter (· < μ) = ∅ by ext a; simp; intro h; subst h; exact le_rfl]; simp

lemma orientSign_sq (μ : Fin 4) (J : Finset (Fin 4)) : orientSign μ J * orientSign μ J = 1 := by
  unfold orientSign; rw [← pow_add, ← two_mul, pow_mul]; norm_num

lemma orientSign_anticomm {μ ν : Fin 4} {J : Finset (Fin 4)} (hne : μ ≠ ν) (hμ : μ ∈ J) (hν : ν ∈ J) :
    orientSign μ J * orientSign ν (J.erase μ) + orientSign ν J * orientSign μ (J.erase ν) = 0 := by
  have hlt : ∀ {a b : Fin 4}, a < b → a ∈ J → b ∈ J →
      orientSign a J * orientSign b (J.erase a) + orientSign b J * orientSign a (J.erase b) = 0 := by
    intro a b hab ha hb
    have h1 : (J.erase b).filter (· < a) = J.filter (· < a) := by
      ext ρ; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hρ⟩, h⟩ => ⟨hρ, h⟩, fun ⟨hρ, h⟩ => ⟨⟨(lt_trans h hab).ne, hρ⟩, h⟩⟩
    have h2 : J.filter (· < b) = insert a ((J.erase a).filter (· < b)) := by
      ext ρ; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun ⟨hρ, h⟩ => by by_cases he : ρ = a; (exact Or.inl he); exact Or.inr ⟨⟨he, hρ⟩, h⟩,
        fun h => h.elim (fun he => he ▸ ⟨ha, hab⟩) fun ⟨⟨_, hρ⟩, hl⟩ => ⟨hρ, hl⟩⟩
    unfold orientSign; rw [h1, h2, Finset.card_insert_of_notMem (by simp), pow_succ]; ring
  rcases lt_or_gt_of_ne hne with h | h; exact hlt h hμ hν; rw [add_comm]; exact hlt h hν hμ

/-- Signed cellular coboundary `d_k : SCochain R L k →ₗ[R] SCochain R L (k + 1)`. -/
def sd (R : Type*) [CommRing R] (L : Fin 4 → ℕ) (k : ℕ) : SCochain R L k →ₗ[R] SCochain R L (k + 1) where
  toFun ω c :=
    ∑ μ : Fin 4, if h : μ ∈ c.1.1 then
      (orientSign μ c.1.1 : R) * (ω (⟨c.1.1.erase μ, card_erase_of_mem c.1.2 h⟩, c.2 + stepVec L μ) -
        ω (⟨c.1.1.erase μ, card_erase_of_mem c.1.2 h⟩, c.2)) else 0
  map_add' ω₁ ω₂ := by ext c; simp only [Pi.add_apply, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> ring
  map_smul' r ω := by ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> ring

/-- Exact nilpotency `d_{k+1} ∘ d_k = 0` over every commutative ring `R` and every `k : ℕ`. -/
theorem sd_comp_sd (R : Type*) [CommRing R] (L : Fin 4 → ℕ) (k : ℕ) (ω : SCochain R L k) :
    sd R L (k + 1) (sd R L k ω) = 0 := by
  ext ⟨J, x⟩; simp only [sd, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  let F : Fin 4 → Fin 4 → R := fun μ ν =>
    if hμ : μ ∈ J.1 then if hν : ν ∈ J.1.erase μ then
      (orientSign μ J.1 : R) * (orientSign ν (J.1.erase μ) : R) *
        ((ω (⟨(J.1.erase μ).erase ν, card_erase_of_mem (card_erase_of_mem J.2 hμ) hν⟩, x + stepVec L μ + stepVec L ν) -
          ω (⟨(J.1.erase μ).erase ν, card_erase_of_mem (card_erase_of_mem J.2 hμ) hν⟩, x + stepVec L μ)) -
         (ω (⟨(J.1.erase μ).erase ν, card_erase_of_mem (card_erase_of_mem J.2 hμ) hν⟩, x + stepVec L ν) -
          ω (⟨(J.1.erase μ).erase ν, card_erase_of_mem (card_erase_of_mem J.2 hμ) hν⟩, x)))
    else 0 else 0
  have hExp : (∑ μ : Fin 4, if hμ : μ ∈ J.1 then (orientSign μ J.1 : R) *
      ((∑ ν : Fin 4, if hν : ν ∈ J.1.erase μ then (orientSign ν (J.1.erase μ) : R) *
          (ω (⟨(J.1.erase μ).erase ν, card_erase_of_mem (card_erase_of_mem J.2 hμ) hν⟩, x + stepVec L μ + stepVec L ν) -
           ω (⟨(J.1.erase μ).erase ν, card_erase_of_mem (card_erase_of_mem J.2 hμ) hν⟩, x + stepVec L μ)) else 0) -
       (∑ ν : Fin 4, if hν : ν ∈ J.1.erase μ then (orientSign ν (J.1.erase μ) : R) *
          (ω (⟨(J.1.erase μ).erase ν, card_erase_of_mem (card_erase_of_mem J.2 hμ) hν⟩, x + stepVec L ν) -
           ω (⟨(J.1.erase μ).erase ν, card_erase_of_mem (card_erase_of_mem J.2 hμ) hν⟩, x)) else 0)) else 0) =
      ∑ p : Fin 4 × Fin 4, F p.1 p.2 := by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun μ _ => ?_; dsimp only [F]; split_ifs with hμ
    · rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_; split_ifs <;> ring
    · simp
  rw [hExp]
  have hAnti : ∀ μ ν : Fin 4, F μ ν + F ν μ = 0 := fun μ ν => by
    dsimp only [F]; by_cases hμ : μ ∈ J.1 <;> by_cases hν : ν ∈ J.1
    · by_cases hEq : μ = ν
      · subst hEq; simp [hμ]
      · have hν' : ν ∈ J.1.erase μ := Finset.mem_erase.mpr ⟨Ne.symm hEq, hν⟩
        have hμ' : μ ∈ J.1.erase ν := Finset.mem_erase.mpr ⟨hEq, hμ⟩
        rw [dif_pos hμ, dif_pos hν', dif_pos hν, dif_pos hμ']
        have hDir : (⟨(J.1.erase μ).erase ν, card_erase_of_mem (card_erase_of_mem J.2 hμ) hν'⟩ : Dir k) =
            ⟨(J.1.erase ν).erase μ, card_erase_of_mem (card_erase_of_mem J.2 hν) hμ'⟩ := Subtype.ext Finset.erase_right_comm
        have hStep : x + stepVec L μ + stepVec L ν = x + stepVec L ν + stepVec L μ := by abel
        rw [hDir, hStep]
        have hSign : (orientSign μ J.1 : R) * (orientSign ν (J.1.erase μ) : R) + (orientSign ν J.1 : R) * (orientSign μ (J.1.erase ν) : R) = 0 := by
          have h := congrArg (Int.cast (R := R)) (orientSign_anticomm hEq hμ hν); push_cast at h; exact h
        linear_combination (ω (⟨(J.1.erase ν).erase μ, card_erase_of_mem (card_erase_of_mem J.2 hν) hμ'⟩, x + stepVec L ν + stepVec L μ) -
          ω (⟨(J.1.erase ν).erase μ, card_erase_of_mem (card_erase_of_mem J.2 hν) hμ'⟩, x + stepVec L μ) -
          ω (⟨(J.1.erase ν).erase μ, card_erase_of_mem (card_erase_of_mem J.2 hν) hμ'⟩, x + stepVec L ν) +
          ω (⟨(J.1.erase ν).erase μ, card_erase_of_mem (card_erase_of_mem J.2 hν) hμ'⟩, x)) * hSign
    · simp [hμ, hν]
    · simp [hμ, hν]
    · simp [hμ, hν]
  have hDiag : ∀ μ : Fin 4, F μ μ = 0 := fun μ => by
    dsimp only [F]; split_ifs with h1 h2; exact absurd rfl (Finset.mem_erase.mp h2).1; rfl; rfl
  let Slt := (Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1 < p.2
  let Sgt := (Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p => p.2 < p.1
  let Seq := (Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1 = p.2
  have hPart : (Finset.univ : Finset (Fin 4 × Fin 4)) = Slt ∪ (Sgt ∪ Seq) := by
    ext ⟨a, b⟩; simp only [Slt, Sgt, Seq, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy a b with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)
  have hD1 : Disjoint Slt (Sgt ∪ Seq) := Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by simp only [Slt, Sgt, Seq, Finset.mem_filter, Finset.mem_union] at h1 h2; omega
  have hD2 : Disjoint Sgt Seq := Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by simp only [Sgt, Seq, Finset.mem_filter] at h1 h2; omega
  have hSwap : ∑ p ∈ Sgt, F p.1 p.2 = ∑ p ∈ Slt, F p.2 p.1 :=
    Finset.sum_nbij' Prod.swap Prod.swap (fun p hp => by simp [Slt, Sgt] at hp ⊢; exact hp)
      (fun p hp => by simp [Slt, Sgt] at hp ⊢; exact hp) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hSeqZero : ∑ p ∈ Seq, F p.1 p.2 = 0 := Finset.sum_eq_zero fun p hp => by rw [(Finset.mem_filter.mp hp).2]; exact hDiag p.2
  rw [hPart, Finset.sum_union hD1, Finset.sum_union hD2, hSwap, hSeqZero, add_zero, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun p _ => hAnti p.1 p.2

/-- Exact discrete adjoint (codifferential) `d_k* : SCochain R L (k + 1) →ₗ[R] SCochain R L k`. -/
def sdAdj (R : Type*) [CommRing R] (L : Fin 4 → ℕ) (k : ℕ) : SCochain R L (k + 1) →ₗ[R] SCochain R L k where
  toFun η c :=
    ∑ μ : Fin 4, if h : μ ∉ c.1.1 then
      (orientSign μ (insert μ c.1.1) : R) * (η (⟨insert μ c.1.1, card_insert_of_not_mem c.1.2 h⟩, c.2 - stepVec L μ) -
        η (⟨insert μ c.1.1, card_insert_of_not_mem c.1.2 h⟩, c.2)) else 0
  map_add' η₁ η₂ := by ext c; simp only [Pi.add_apply, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> ring
  map_smul' r η := by ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> ring

/-- Standard cochain dot product `⟨α, β⟩ = ∑_c α(c) β(c)` on `T⁴(L)`. -/
def cochainDot (R : Type*) [CommRing R] {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {k : ℕ} (α β : SCochain R L k) : R :=
  ∑ c : Cell L k, α c * β c

/-- Exact discrete integration by parts `⟨d_k α, β⟩ = ⟨α, d_k* β⟩`. -/
theorem cochainDot_sd_eq_sdAdj (R : Type*) [CommRing R] {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {k : ℕ}
    (α : SCochain R L k) (β : SCochain R L (k + 1)) :
    cochainDot R (sd R L k α) β = cochainDot R α (sdAdj R L k β) := by
  unfold cochainDot; simp only [sd, sdAdj, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Fintype.sum_prod_type]; conv_rhs => rw [Fintype.sum_prod_type]
  let fL : Dir (k + 1) → R := fun J => if h : μ ∈ J.1 then
    ∑ x : Vertex L, (orientSign μ J.1 : R) * (α (⟨J.1.erase μ, card_erase_of_mem J.2 h⟩, x + stepVec L μ) -
      α (⟨J.1.erase μ, card_erase_of_mem J.2 h⟩, x)) * β (J, x) else 0
  let fR : Dir k → R := fun I => if h : μ ∉ I.1 then
    ∑ x : Vertex L, α (I, x) * ((orientSign μ (insert μ I.1) : R) *
      (β (⟨insert μ I.1, card_insert_of_not_mem I.2 h⟩, x - stepVec L μ) -
       β (⟨insert μ I.1, card_insert_of_not_mem I.2 h⟩, x))) else 0
  have hL : (∑ J : Dir (k + 1), ∑ x : Vertex L, (if h : μ ∈ J.1 then (orientSign μ J.1 : R) *
      (α (⟨J.1.erase μ, card_erase_of_mem J.2 h⟩, x + stepVec L μ) - α (⟨J.1.erase μ, card_erase_of_mem J.2 h⟩, x)) else 0) * β (J, x)) =
      ∑ J ∈ (Finset.univ : Finset (Dir (k + 1))).filter (fun J => μ ∈ J.1), fL J := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun J _ => ?_; dsimp only [fL]; split_ifs with h <;> simp
  have hR : (∑ I : Dir k, ∑ x : Vertex L, α (I, x) * (if h : μ ∉ I.1 then (orientSign μ (insert μ I.1) : R) *
      (β (⟨insert μ I.1, card_insert_of_not_mem I.2 h⟩, x - stepVec L μ) - β (⟨insert μ I.1, card_insert_of_not_mem I.2 h⟩, x)) else 0)) =
      ∑ I ∈ (Finset.univ : Finset (Dir k)).filter (fun I => μ ∉ I.1), fR I := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun I _ => ?_; dsimp only [fR]; split_ifs with h <;> simp
  rw [hL, hR]
  by_cases hNe : ((Finset.univ : Finset (Dir (k + 1))).filter (fun J => μ ∈ J.1)).Nonempty
  · obtain ⟨J₀, hJ₀⟩ := hNe; have hμ₀ : μ ∈ J₀.1 := (Finset.mem_filter.mp hJ₀).2
    let I₀ : Dir k := ⟨J₀.1.erase μ, card_erase_of_mem J₀.2 hμ₀⟩
    refine Finset.sum_nbij' (fun J => if h : μ ∈ J.1 then ⟨J.1.erase μ, card_erase_of_mem J.2 h⟩ else I₀)
      (fun I => if h : μ ∉ I.1 then ⟨insert μ I.1, card_insert_of_not_mem I.2 h⟩ else J₀) ?_ ?_ ?_ ?_ ?_
    · intro J hJ; have hμ : μ ∈ J.1 := (Finset.mem_filter.mp hJ).2; simp [hμ]
    · intro I hI; have hμ : μ ∉ I.1 := (Finset.mem_filter.mp hI).2; simp [hμ]
    · intro J hJ; have hμ : μ ∈ J.1 := (Finset.mem_filter.mp hJ).2
      simp only [dif_pos hμ, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, not_false_eq_true, ↓reduceDIte]
      exact Subtype.ext (Finset.insert_erase hμ)
    · intro I hI; have hμ : μ ∉ I.1 := (Finset.mem_filter.mp hI).2
      simp only [dif_pos hμ, Finset.mem_insert_self, ↓reduceDIte]; exact Subtype.ext (Finset.erase_insert hμ)
    · intro J hJ; have hμ : μ ∈ J.1 := (Finset.mem_filter.mp hJ).2
      let I : Dir k := ⟨J.1.erase μ, card_erase_of_mem J.2 hμ⟩
      have hNot : μ ∉ I.1 := Finset.notMem_erase μ J.1
      have hIns : (⟨insert μ I.1, card_insert_of_not_mem I.2 hNot⟩ : Dir (k + 1)) = J := Subtype.ext (Finset.insert_erase hμ)
      dsimp only [fL, fR]; rw [dif_pos hμ, dif_pos hμ, dif_pos hNot]
      have hEq1 : ∀ x : Vertex L, (orientSign μ J.1 : R) * (α (I, x + stepVec L μ) - α (I, x)) * β (J, x) =
          (orientSign μ J.1 : R) * (α (I, x + stepVec L μ) * β (J, x)) - (orientSign μ J.1 : R) * (α (I, x) * β (J, x)) := fun _ => by ring
      have hEq2 : ∀ x : Vertex L, α (I, x) * ((orientSign μ (insert μ I.1) : R) *
          (β (⟨insert μ I.1, card_insert_of_not_mem I.2 hNot⟩, x - stepVec L μ) - β (⟨insert μ I.1, card_insert_of_not_mem I.2 hNot⟩, x))) =
          (orientSign μ J.1 : R) * (α (I, x) * β (J, x - stepVec L μ)) - (orientSign μ J.1 : R) * (α (I, x) * β (J, x)) := fun x => by
        rw [hIns, Finset.insert_erase hμ]; ring
      change (∑ x : Vertex L, (orientSign μ J.1 : R) * (α (I, x + stepVec L μ) - α (I, x)) * β (J, x)) =
          ∑ x : Vertex L, α (I, x) * ((orientSign μ (insert μ I.1) : R) *
            (β (⟨insert μ I.1, card_insert_of_not_mem I.2 hNot⟩, x - stepVec L μ) - β (⟨insert μ I.1, card_insert_of_not_mem I.2 hNot⟩, x)))
      simp_rw [hEq1, hEq2, Finset.sum_sub_distrib]; congr 1
      exact Fintype.sum_equiv (Equiv.addRight (stepVec L μ)) _ _ fun x => by dsimp only [Equiv.coe_addRight]; rw [add_sub_cancel_right]
  · have hEmpty1 : (Finset.univ : Finset (Dir (k + 1))).filter (fun J => μ ∈ J.1) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNe
    have hEmpty2 : (Finset.univ : Finset (Dir k)).filter (fun I => μ ∉ I.1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro I hI
      have hμ : μ ∉ I.1 := (Finset.mem_filter.mp hI).2
      have hMem : (⟨insert μ I.1, card_insert_of_not_mem I.2 hμ⟩ : Dir (k + 1)) ∈ (Finset.univ : Finset (Dir (k + 1))).filter (fun J => μ ∈ J.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
      rw [hEmpty1] at hMem; exact Finset.notMem_empty _ hMem
    rw [hEmpty1, hEmpty2, Finset.sum_empty, Finset.sum_empty]

theorem sdAdj_comp_sdAdj (R : Type*) [CommRing R] {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {k : ℕ}
    (β : SCochain R L (k + 2)) : sdAdj R L k (sdAdj R L (k + 1) β) = 0 := by
  classical ext c
  have h := cochainDot_sd_eq_sdAdj R (Pi.single c (1 : R)) (sdAdj R L (k + 1) β)
  rw [← cochainDot_sd_eq_sdAdj, sd_comp_sd] at h
  have hL : cochainDot R (0 : SCochain R L (k + 2)) β = 0 := by unfold cochainDot; simp
  have hR : cochainDot R (Pi.single c (1 : R)) (sdAdj R L k (sdAdj R L (k + 1) β)) = sdAdj R L k (sdAdj R L (k + 1) β) c := by
    unfold cochainDot; simp [Pi.single_apply]
  rw [hL, hR] at h; exact h.symm

/-- Canonical 1-direction `{μ}` and 1-cell `({μ}, x)`. -/
def dir1 (μ : Fin 4) : Dir 1 := ⟨{μ}, Finset.card_singleton μ⟩
def edgeCell (L : Fin 4 → ℕ) (μ : Fin 4) (x : Vertex L) : Cell L 1 := (dir1 μ, x)

def dir1Equiv : Fin 4 ≃ Dir 1 where
  toFun := dir1
  invFun I := (Finset.card_eq_one.mp I.2).choose
  left_inv μ := by have h := (Finset.card_eq_one.mp (dir1 μ).2).choose_spec; exact Finset.singleton_injective h.symm
  right_inv I := Subtype.ext (Finset.card_eq_one.mp I.2).choose_spec.symm

def edgeCellEquiv (L : Fin 4 → ℕ) : (Fin 4 × Vertex L) ≃ Cell L 1 := Equiv.prodCongr dir1Equiv (Equiv.refl _)

end SignedComplex

/-! ### 2. 1-Form Hodge Laplacian `Δ₁ = d₀ d₀* + d₁* d₁` & Zero-Mean Spectral Positivity -/

section HodgeLaplacian

/-- 1-form Hodge Laplacian `Δ₁ = d₀ d₀* + d₁* d₁` on `T⁴(L)`. -/
def hodgeLap1 (R : Type*) [CommRing R] (L : Fin 4 → ℕ) : SCochain R L 1 →ₗ[R] SCochain R L 1 :=
  (sd R L 0).comp (sdAdj R L 0) + (sdAdj R L 1).comp (sd R L 1)

/-- **Exact Componentwise Decoupling:** `Δ₁` acts identically on each link polarization `μ` as the
4D scalar discrete Laplacian `∑_ν (2 A_μ(x) - A_μ(x + e_ν) - A_μ(x - e_ν))`. -/
theorem hodgeLap1_apply (R : Type*) [CommRing R] (L : Fin 4 → ℕ) (A : SCochain R L 1) (μ : Fin 4) (x : Vertex L) :
    hodgeLap1 R L A (edgeCell L μ x) =
      ∑ ν : Fin 4, (2 * A (edgeCell L μ x) - A (edgeCell L μ (x + stepVec L ν)) - A (edgeCell L μ (x - stepVec L ν))) := by
  have h0 : sd R L 0 (sdAdj R L 0 A) (edgeCell L μ x) =
      ∑ ν : Fin 4, ((A (edgeCell L ν (x + stepVec L μ - stepVec L ν)) - A (edgeCell L ν (x + stepVec L μ))) -
        (A (edgeCell L ν (x - stepVec L ν)) - A (edgeCell L ν x))) := by
    simp only [sd, sdAdj, edgeCell, dir1, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single μ (fun ρ _ hρ => by simp [hρ]) (fun h => absurd (Finset.mem_univ μ) h)]
    have hS : (orientSign μ {μ} : R) = 1 := by rw [orientSign_singleton, Int.cast_one]
    have hE : ({μ} : Finset (Fin 4)).erase μ = ∅ := Finset.erase_singleton μ
    simp only [Finset.mem_singleton_self, ↓reduceDIte, hS, one_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hSν : (orientSign ν {ν} : R) = 1 := by rw [orientSign_singleton, Int.cast_one]
    simp only [hE, Finset.notMem_empty, not_false_eq_true, ↓reduceDIte]
    change (orientSign ν {ν} : R) * (A (⟨{ν}, _⟩, _) - A (⟨{ν}, _⟩, _)) - (orientSign ν {ν} : R) * (A (⟨{ν}, _⟩, _) - A (⟨{ν}, _⟩, _)) = _
    rw [hSν, one_mul, one_mul]
  have h1 : sdAdj R L 1 (sd R L 1 A) (edgeCell L μ x) =
      ∑ ν : Fin 4, if ν = μ then 0 else
        (2 * A (edgeCell L μ x) - A (edgeCell L μ (x + stepVec L ν)) - A (edgeCell L μ (x - stepVec L ν))) -
        ((A (edgeCell L ν (x + stepVec L μ - stepVec L ν)) - A (edgeCell L ν (x + stepVec L μ))) -
         (A (edgeCell L ν (x - stepVec L ν)) - A (edgeCell L ν x))) := by
    simp only [sdAdj, sd, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases hEq : ν = μ
    · subst hEq; simp [edgeCell, dir1]
    · have hNot : ν ∉ (edgeCell L μ x).1.1 := by simp [edgeCell, dir1, hEq]
      rw [dif_pos hNot, if_neg hEq]
      let J : Finset (Fin 4) := insert ν {μ}
      have hSub : ∀ y : Vertex L, (∑ ρ : Fin 4, if hρ : ρ ∈ J then (orientSign ρ J : R) *
          (A (⟨J.erase ρ, card_erase_of_mem (card_insert_of_not_mem (Finset.card_singleton μ) (by simpa [edgeCell, dir1] using hNot)) hρ⟩, y + stepVec L ρ) -
           A (⟨J.erase ρ, card_erase_of_mem (card_insert_of_not_mem (Finset.card_singleton μ) (by simpa [edgeCell, dir1] using hNot)) hρ⟩, y)) else 0) =
          (orientSign ν J : R) * (A (edgeCell L μ (y + stepVec L ν)) - A (edgeCell L μ y)) +
          (orientSign μ J : R) * (A (edgeCell L ν (y + stepVec L μ)) - A (edgeCell L ν y)) := fun y => by
        rw [Finset.sum_eq_add ν μ hEq (fun ρ _ hρ => by simp [J, hρ.1, hρ.2])
          (fun h => absurd (Finset.mem_univ ν) h) (fun h => absurd (Finset.mem_univ μ) h)]
        have hνJ : ν ∈ J := Finset.mem_insert_self _ _
        have hμJ : μ ∈ J := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hErν : J.erase ν = {μ} := Finset.erase_insert (by simpa [edgeCell, dir1] using hNot)
        have hErμ : J.erase μ = {ν} := by ext ρ; simp only [J, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun ⟨h1, h2⟩ => h2.resolve_right h1, fun h => ⟨h ▸ hEq, Or.inl h⟩⟩
        rw [dif_pos hνJ, dif_pos hμJ]
        have hd1 : (⟨J.erase ν, card_erase_of_mem (card_insert_of_not_mem (Finset.card_singleton μ) (by simpa [edgeCell, dir1] using hNot)) hνJ⟩ : Dir 1) = dir1 μ := Subtype.ext hErν
        have hd2 : (⟨J.erase μ, card_erase_of_mem (card_insert_of_not_mem (Finset.card_singleton μ) (by simpa [edgeCell, dir1] using hNot)) hμJ⟩ : Dir 1) = dir1 ν := Subtype.ext hErμ
        rw [hd1, hd2]; rfl
      change (orientSign ν J : R) * ((∑ ρ : Fin 4, if hρ : ρ ∈ J then (orientSign ρ J : R) *
          (A (⟨J.erase ρ, _⟩, (x - stepVec L ν) + stepVec L ρ) - A (⟨J.erase ρ, _⟩, x - stepVec L ν)) else 0) -
        (∑ ρ : Fin 4, if hρ : ρ ∈ J then (orientSign ρ J : R) *
          (A (⟨J.erase ρ, _⟩, x + stepVec L ρ) - A (⟨J.erase ρ, _⟩, x)) else 0)) = _
      rw [hSub (x - stepVec L ν), hSub x]
      have hSq : (orientSign ν J : R) * (orientSign ν J : R) = 1 := by
        have h := congrArg (Int.cast (R := R)) (orientSign_sq ν J); push_cast at h; exact h
      have hAnti : (orientSign ν J : R) * (orientSign μ J : R) = -1 := by
        have h := orientSign_anticomm hEq (Finset.mem_insert_self ν {μ}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self μ))
        have h1 : orientSign μ (J.erase ν) = 1 := by rw [Finset.erase_insert (by simpa [edgeCell, dir1] using hNot)]; exact orientSign_singleton μ
        have h2 : orientSign ν (J.erase μ) = 1 := by
          have hErμ : J.erase μ = {ν} := by ext ρ; simp only [J, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun ⟨h1, h2⟩ => h2.resolve_right h1, fun h => ⟨h ▸ hEq, Or.inl h⟩⟩
          rw [hErμ]; exact orientSign_singleton ν
        have hSq' : orientSign ν J * orientSign ν J = 1 := orientSign_sq ν J
        have hZ : orientSign ν J * orientSign μ J = -1 := by
          have h0 : orientSign ν J + orientSign μ J = 0 := by rw [h1, h2, mul_one, mul_one] at h; exact h
          have hμEq : orientSign μ J = -orientSign ν J := by linarith
          rw [hμEq]; linear_combination -hSq'
        have hc := congrArg (Int.cast (R := R)) hZ; push_cast at hc; exact hc
      have hShift1 : x - stepVec L ν + stepVec L ν = x := sub_add_cancel _ _
      have hShift2 : x - stepVec L ν + stepVec L μ = x + stepVec L μ - stepVec L ν := by abel
      rw [hShift1, hShift2]
      linear_combination (2 * A (edgeCell L μ x) - A (edgeCell L μ (x + stepVec L ν)) - A (edgeCell L μ (x - stepVec L ν))) * hSq +
        (A (edgeCell L ν (x + stepVec L μ - stepVec L ν)) - A (edgeCell L ν (x - stepVec L ν)) - A (edgeCell L ν (x + stepVec L μ)) + A (edgeCell L ν x)) * hAnti
  change sd R L 0 (sdAdj R L 0 A) (edgeCell L μ x) + sdAdj R L 1 (sd R L 1 A) (edgeCell L μ x) = _
  rw [h0, h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_; split_ifs with hEq
  · subst hEq; rw [add_sub_cancel_right, add_zero]; ring
  · ring

/-- Exact Dirichlet energy identity `⟨A, Δ₁ A⟩ = ∑_{μ, ν, x} (A_μ(x + e_ν) - A_μ(x))²`. -/
theorem cochainDot_hodgeLap1_eq_sum_diff_sq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (A : SCochain ℝ L 1) :
    cochainDot ℝ A (hodgeLap1 ℝ L A) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ x : Vertex L, (A (edgeCell L μ (x + stepVec L ν)) - A (edgeCell L μ x)) ^ 2 := by
  unfold cochainDot
  rw [← Fintype.sum_equiv (edgeCellEquiv L) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [edgeCellEquiv, Equiv.prodCongr_apply, dir1Equiv, Equiv.coe_fn_mk]
  change ∑ x : Vertex L, A (edgeCell L μ x) * hodgeLap1 ℝ L A (edgeCell L μ x) = _
  simp_rw [hodgeLap1_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hShift : ∑ x : Vertex L, A (edgeCell L μ x) * A (edgeCell L μ (x - stepVec L ν)) =
      ∑ x : Vertex L, A (edgeCell L μ (x + stepVec L ν)) * A (edgeCell L μ x) :=
    Fintype.sum_equiv (Equiv.subRight (stepVec L ν)) _ _ fun x => by simp
  have hSqShift : ∑ x : Vertex L, A (edgeCell L μ (x + stepVec L ν)) ^ 2 = ∑ x : Vertex L, A (edgeCell L μ x) ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight (stepVec L ν)) _ _ fun _ => rfl
  have h1 : ∑ x : Vertex L, A (edgeCell L μ x) * (2 * A (edgeCell L μ x) - A (edgeCell L μ (x + stepVec L ν)) - A (edgeCell L μ (x - stepVec L ν))) =
      2 * (∑ x : Vertex L, A (edgeCell L μ x) ^ 2) - (∑ x : Vertex L, A (edgeCell L μ x) * A (edgeCell L μ (x + stepVec L ν))) -
        (∑ x : Vertex L, A (edgeCell L μ x) * A (edgeCell L μ (x - stepVec L ν))) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, show ∀ x, A (edgeCell L μ x) * (2 * A (edgeCell L μ x)) = 2 * A (edgeCell L μ x) ^ 2 from fun _ => by ring, ← Finset.mul_sum]
  have h2 : ∑ x : Vertex L, (A (edgeCell L μ (x + stepVec L ν)) - A (edgeCell L μ x)) ^ 2 =
      (∑ x : Vertex L, A (edgeCell L μ (x + stepVec L ν)) ^ 2) - 2 * (∑ x : Vertex L, A (edgeCell L μ (x + stepVec L ν)) * A (edgeCell L μ x)) +
        (∑ x : Vertex L, A (edgeCell L μ x) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, show ∀ x, 2 * A (edgeCell L μ (x + stepVec L ν)) * A (edgeCell L μ x) = 2 * (A (edgeCell L μ (x + stepVec L ν)) * A (edgeCell L μ x)) from fun _ => by ring, ← Finset.mul_sum]
  have hComm : ∑ x : Vertex L, A (edgeCell L μ x) * A (edgeCell L μ (x + stepVec L ν)) = ∑ x : Vertex L, A (edgeCell L μ (x + stepVec L ν)) * A (edgeCell L μ x) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1, h2, hShift, hSqShift, hComm]; ring

/-- Zero-mean real 1-cochain subspace `E₀ = {A ∈ ℝ^{C¹} | ∀ μ, ∑_x A_μ(x) = 0}` with Euclidean inner product. -/
def ZeroMean1 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : Submodule ℝ (EuclideanSpace ℝ (Cell L 1)) where
  carrier := {A | ∀ μ : Fin 4, ∑ x : Vertex L, A.ofLp (edgeCell L μ x) = 0}
  add_mem' ha hb μ := by simp [Finset.sum_add_distrib, ha μ, hb μ]
  zero_mem' μ := by simp
  smul_mem' r _ ha μ := by simp [← Finset.mul_sum, ha μ]

/-- Restriction of the 1-form Hodge Laplacian `Δ₁` to the zero-mean subspace `ZeroMean1 L`. -/
def spinWaveOp (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : ZeroMean1 L →ₗ[ℝ] ZeroMean1 L where
  toFun A := ⟨WithLp.toLp 2 (hodgeLap1 ℝ L A.1.ofLp), fun μ => by
    simp only [hodgeLap1_apply]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ν _ => ?_
    have hP : ∑ x : Vertex L, A.1.ofLp (edgeCell L μ (x + stepVec L ν)) = ∑ x : Vertex L, A.1.ofLp (edgeCell L μ x) :=
      Fintype.sum_equiv (Equiv.addRight (stepVec L ν)) _ _ fun _ => rfl
    have hM : ∑ x : Vertex L, A.1.ofLp (edgeCell L μ (x - stepVec L ν)) = ∑ x : Vertex L, A.1.ofLp (edgeCell L μ x) :=
      Fintype.sum_equiv (Equiv.subRight (stepVec L ν)) _ _ fun _ => rfl
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hP, hM]; ring⟩
  map_add' A B := Subtype.ext (by ext c; exact congrFun (map_add (hodgeLap1 ℝ L) A.1.ofLp B.1.ofLp) c)
  map_smul' r A := Subtype.ext (by ext c; exact congrFun (map_smul (hodgeLap1 ℝ L) r A.1.ofLp) c)

lemma inner_zeroMean1_eq_cochainDot {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (A B : ZeroMean1 L) :
    inner ℝ A B = cochainDot ℝ A.1.ofLp B.1.ofLp := by
  change ∑ c : Cell L 1, B.1.ofLp c * A.1.ofLp c = ∑ c : Cell L 1, A.1.ofLp c * B.1.ofLp c
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem spinWaveOp_isSymmetric (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : (spinWaveOp L).IsSymmetric := fun A B => by
  rw [inner_zeroMean1_eq_cochainDot, inner_zeroMean1_eq_cochainDot]
  change cochainDot ℝ (hodgeLap1 ℝ L A.1.ofLp) B.1.ofLp = cochainDot ℝ A.1.ofLp (hodgeLap1 ℝ L B.1.ofLp)
  have hSym : ∀ X Y : SCochain ℝ L 1, cochainDot ℝ (hodgeLap1 ℝ L X) Y = cochainDot ℝ X (hodgeLap1 ℝ L Y) := fun X Y => by
    have hD : ∀ (α β : SCochain ℝ L 1), cochainDot ℝ α β = cochainDot ℝ β α := fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hD0 : ∀ (α β : SCochain ℝ L 0), cochainDot ℝ α β = cochainDot ℝ β α := fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hD2 : ∀ (α β : SCochain ℝ L 2), cochainDot ℝ α β = cochainDot ℝ β α := fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hA1 : cochainDot ℝ (sd ℝ L 0 (sdAdj ℝ L 0 X)) Y = cochainDot ℝ X (sd ℝ L 0 (sdAdj ℝ L 0 Y)) :=
      (cochainDot_sd_eq_sdAdj ℝ (sdAdj ℝ L 0 X) Y).trans (by rw [hD0, ← cochainDot_sd_eq_sdAdj, hD])
    have hA2 : cochainDot ℝ (sdAdj ℝ L 1 (sd ℝ L 1 X)) Y = cochainDot ℝ X (sdAdj ℝ L 1 (sd ℝ L 1 Y)) := by
      rw [hD, ← cochainDot_sd_eq_sdAdj, hD2, cochainDot_sd_eq_sdAdj]
    have hAddL : cochainDot ℝ (hodgeLap1 ℝ L X) Y = cochainDot ℝ (sd ℝ L 0 (sdAdj ℝ L 0 X)) Y + cochainDot ℝ (sdAdj ℝ L 1 (sd ℝ L 1 X)) Y := by
      unfold cochainDot; simp only [hodgeLap1, LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hAddR : cochainDot ℝ X (hodgeLap1 ℝ L Y) = cochainDot ℝ X (sd ℝ L 0 (sdAdj ℝ L 0 Y)) + cochainDot ℝ X (sdAdj ℝ L 1 (sd ℝ L 1 Y)) := by
      unfold cochainDot; simp only [hodgeLap1, LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hAddL, hAddR, hA1, hA2]
  exact hSym A.1.ofLp B.1.ofLp

/-- Strict positive-definiteness of `Δ₁` on `ZeroMean1 L`: `0 < ⟨A, Δ₁ A⟩` for every nonzero `A ∈ E₀`. -/
theorem spinWaveOp_posDef (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {A : ZeroMean1 L} (hA : A ≠ 0) :
    0 < inner ℝ A (spinWaveOp L A) := by
  rw [inner_zeroMean1_eq_cochainDot]; change 0 < cochainDot ℝ A.1.ofLp (hodgeLap1 ℝ L A.1.ofLp)
  rw [cochainDot_hodgeLap1_eq_sum_diff_sq]
  have hnn : 0 ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ x : Vertex L, (A.1.ofLp (edgeCell L μ (x + stepVec L ν)) - A.1.ofLp (edgeCell L μ x)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine lt_of_le_of_ne hnn fun hEq => hA ?_
  have hAllZero : ∀ (μ ν : Fin 4) (x : Vertex L), A.1.ofLp (edgeCell L μ (x + stepVec L ν)) = A.1.ofLp (edgeCell L μ x) := by
    intro μ ν x
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hEq.symm μ (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h1 ν (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h2 x (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h3)
  have hConst : ∀ (μ : Fin 4) (x : Vertex L), A.1.ofLp (edgeCell L μ x) = A.1.ofLp (edgeCell L μ 0) := by
    intro μ x
    have hStepN : ∀ (ν : Fin 4) (n : ℕ) (y : Vertex L), A.1.ofLp (edgeCell L μ (y + n • stepVec L ν)) = A.1.ofLp (edgeCell L μ y) := fun ν n => by
      induction n with
      | zero => intro y; simp
      | succ n ih => intro y; rw [add_nsmul, one_nsmul, ← add_assoc, hAllZero μ ν, ih]
    have hxEq : x = (((0 + (x 0).val • stepVec L 0) + (x 1).val • stepVec L 1) + (x 2).val • stepVec L 2) + (x 3).val • stepVec L 3 := by
      ext ρ
      have hEval : ∀ (ν : Fin 4) (n : ℕ), (n • stepVec L ν) ρ = if ρ = ν then (n : ZMod (L ρ)) else 0 := fun ν n => by
        change n • (stepVec L ν ρ) = _
        unfold stepVec
        by_cases h : ρ = ν
        · subst h; simp
        · simp [h]
      simp only [Pi.add_apply, zero_add, hEval]
      fin_cases ρ <;> simp
    conv_lhs => rw [hxEq]
    rw [hStepN 3, hStepN 2, hStepN 1, hStepN 0]
  refine Subtype.ext ?_
  ext ⟨I, x⟩
  obtain ⟨μ, rfl⟩ := dir1Equiv.surjective I
  change A.1.ofLp (edgeCell L μ x) = 0; rw [hConst μ x]
  have hSum : ∑ y : Vertex L, A.1.ofLp (edgeCell L μ y) = (Fintype.card (Vertex L) : ℝ) * A.1.ofLp (edgeCell L μ 0) := by
    simp_rw [hConst μ]; simp
  have hPos : (0 : ℝ) < (Fintype.card (Vertex L) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hZero := A.2 μ; rw [hSum] at hZero; exact (mul_eq_zero.mp hZero).resolve_left hPos.ne'

end HodgeLaplacian

/-! ### 3. Exact Non-Compact 4D Gaussian (Spin-Wave) Expectation via Spectral Decomposition -/

section GaussianExpectation

/-- Exact 1D Gaussian Fourier ratio: `(∫ exp(-(a/2) t² + i c t)) / (∫ exp(-(a/2) t²)) = exp(-c² / (2a))`. -/
private lemma gaussian_1d_ratio {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∫ t : ℝ, Complex.exp ((-(a / 2) * t ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (c : ℂ) * (t : ℂ))) /
      (∫ t : ℝ, Complex.exp ((-(a / 2) * t ^ 2 : ℝ) : ℂ)) =
      (Real.exp (-(c ^ 2 / (2 * a))) : ℂ) := by
  have haC : 0 < ((a / (2 * Real.pi) : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hFG : ∀ m : ℝ, (∫ t : ℝ, Complex.exp ((-(a / 2) * t ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) =
      1 / ((a / (2 * Real.pi) : ℝ) : ℂ) ^ (1 / 2 : ℂ) * Complex.exp ((-(m ^ 2 / (2 * a)) : ℝ) : ℂ) := fun m => by
    have h := congrFun (fourier_gaussian_pi' haC 0) (-m / (2 * Real.pi))
    have hL : (∫ t : ℝ, Complex.exp ((-(a / 2) * t ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) =
        ∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((-m / (2 * Real.pi) : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-Real.pi * ((a / (2 * Real.pi) : ℝ) : ℂ) * (t : ℂ) ^ 2 + 2 * Real.pi * 0 * (t : ℂ)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only; rw [mul_comm, ← Complex.exp_add, ← Complex.exp_add]; congr 1
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast; field_simp [hpi]; ring
    have hR : 1 / ((a / (2 * Real.pi) : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-Real.pi / ((a / (2 * Real.pi) : ℝ) : ℂ) * (((-m / (2 * Real.pi) : ℝ) : ℂ) + Complex.I * 0) ^ 2) =
        1 / ((a / (2 * Real.pi) : ℝ) : ℂ) ^ (1 / 2 : ℂ) * Complex.exp ((-(m ^ 2 / (2 * a)) : ℝ) : ℂ) := by
      congr 2; have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have haNe : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      push_cast; field_simp [hpi, haNe]; ring
    rw [hL, ← hR]; simpa [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using h
  have h0 := hFG 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, zero_pow two_ne_zero, zero_div, neg_zero] at h0
  rw [hFG c, h0]
  have hDenNe : (1 : ℂ) / ((a / (2 * Real.pi) : ℝ) : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    have hNe : ((a / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact div_ne_zero one_ne_zero (fun h => by rw [Complex.cpow_eq_zero_iff] at h; exact hNe h.1)
  rw [mul_div_cancel_left₀ _ hDenNe, Complex.ofReal_exp]

/-- Exact non-compact 4D Gaussian (spin-wave / free lattice photon) Wilson-loop expectation on `T⁴(L)`. -/
def spinWaveWilsonExpect (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) (q : ℤ) (J : ZeroMean1 L) : ℂ :=
  (∫ A : ZeroMean1 L, Complex.exp ((-(β / 2) * inner ℝ A (spinWaveOp L A) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (q : ℂ) * (inner ℝ J A : ℂ))) /
    (∫ A : ZeroMean1 L, Complex.exp ((-(β / 2) * inner ℝ A (spinWaveOp L A) : ℝ) : ℂ))

/-- Spectral Green's function quadratic form `⟨J, Δ₁⁻¹ J⟩` on `ZeroMean1 L`. -/
def spinWaveGreenForm (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (J : ZeroMean1 L) : ℝ :=
  let hS := spinWaveOp_isSymmetric L
  let d := Module.finrank ℝ (ZeroMean1 L)
  let e := hS.eigenvectorBasis (n := d) rfl
  let μ := hS.eigenvalues (n := d) rfl
  ∑ k : Fin d, inner ℝ J (e k) ^ 2 / μ k

/-- Uniqueness / basis-independence: for any `Φ ∈ ZeroMean1 L` solving `Δ₁ Φ = J`, `⟨J, Δ₁⁻¹ J⟩ = ⟨J, Φ⟩`. -/
theorem spinWaveGreenForm_eq_of_solve (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {J Φ : ZeroMean1 L}
    (hΦ : spinWaveOp L Φ = J) : spinWaveGreenForm L J = inner ℝ J Φ := by
  let hS := spinWaveOp_isSymmetric L; let d := Module.finrank ℝ (ZeroMean1 L)
  let e := hS.eigenvectorBasis (n := d) rfl; let μ := hS.eigenvalues (n := d) rfl
  have hμPos : ∀ k : Fin d, 0 < μ k := fun k => by
    have hPos := spinWaveOp_posDef L (e.orthonormal.ne_zero k)
    rwa [hS.apply_eigenvectorBasis (n := d) rfl k, real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow, mul_one] at hPos
  have hCoeff : ∀ k : Fin d, inner ℝ J (e k) = μ k * inner ℝ Φ (e k) := fun k => by
    rw [← hΦ, hS Φ (e k), hS.apply_eigenvectorBasis (n := d) rfl k, real_inner_smul_right]; rfl
  have hParseval : inner ℝ J Φ = ∑ k : Fin d, inner ℝ J (e k) * inner ℝ Φ (e k) := by
    rw [← e.sum_inner_mul_inner J Φ]; exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm (e k) J, real_inner_comm (e k) Φ]
  rw [spinWaveGreenForm, hParseval]; refine Finset.sum_congr rfl fun k _ => ?_
  change inner ℝ J (e k) ^ 2 / μ k = inner ℝ J (e k) * inner ℝ Φ (e k)
  rw [hCoeff k]; field_simp [(hμPos k).ne']

/-- Existence of the unique Green's solution `Φ ∈ ZeroMean1 L` with `Δ₁ Φ = J`. -/
theorem exists_spinWave_solve (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (J : ZeroMean1 L) :
    ∃ Φ : ZeroMean1 L, spinWaveOp L Φ = J := by
  let hS := spinWaveOp_isSymmetric L; let d := Module.finrank ℝ (ZeroMean1 L)
  let e := hS.eigenvectorBasis (n := d) rfl; let μ := hS.eigenvalues (n := d) rfl
  have hμPos : ∀ k : Fin d, 0 < μ k := fun k => by
    have hPos := spinWaveOp_posDef L (e.orthonormal.ne_zero k)
    rwa [hS.apply_eigenvectorBasis (n := d) rfl k, real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow, mul_one] at hPos
  refine ⟨∑ k : Fin d, (inner ℝ (e k) J / μ k) • e k, ?_⟩
  rw [map_sum]
  have hEq : (∑ k : Fin d, spinWaveOp L ((inner ℝ (e k) J / μ k) • e k)) = ∑ k : Fin d, inner ℝ (e k) J • e k :=
    Finset.sum_congr rfl fun k _ => by
      rw [map_smul, hS.apply_eigenvectorBasis (n := d) rfl k]
      change (inner ℝ (e k) J / μ k) • (μ k • e k) = inner ℝ (e k) J • e k
      rw [smul_smul, div_mul_cancel₀ _ (hμPos k).ne']
  rw [hEq, e.sum_repr']

/-- **Exact Free 4D Lattice Photon (Spin-Wave) Expectation:**
`⟨W_{q, J}⟩_SW = exp(-(q² / (2β)) ⟨J, Δ₁⁻¹ J⟩)` for all `β > 0`, `q : ℤ`, `J ∈ ZeroMean1 L`. -/
theorem spinWaveWilsonExpect_eq_exp (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 0 < β)
    (q : ℤ) (J : ZeroMean1 L) :
    spinWaveWilsonExpect L β q J = (Real.exp (-((q : ℝ) ^ 2 / (2 * β)) * spinWaveGreenForm L J) : ℂ) := by
  let hS := spinWaveOp_isSymmetric L; let d := Module.finrank ℝ (ZeroMean1 L)
  let e := hS.eigenvectorBasis (n := d) rfl; let μ := hS.eigenvalues (n := d) rfl
  have hμPos : ∀ k : Fin d, 0 < μ k := fun k => by
    have hPos := spinWaveOp_posDef L (e.orthonormal.ne_zero k)
    rwa [hS.apply_eigenvectorBasis (n := d) rfl k, real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow, mul_one] at hPos
  let eqv : (Fin d → ℝ) ≃ᵐ ZeroMean1 L :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans e.repr.symm.toMeasurableEquiv
  have hMP : MeasurePreserving eqv volume volume :=
    e.repr.symm.measurePreserving.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have hCoord : ∀ y : Fin d → ℝ, eqv y = ∑ k : Fin d, y k • e k := fun y => by
    conv_lhs => rw [← e.sum_repr' (eqv y)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← e.repr_apply_apply, show e.repr (eqv y) = WithLp.toLp 2 y from e.repr.apply_symm_apply _]
  have hQuad : ∀ y : Fin d → ℝ, inner ℝ (eqv y) (spinWaveOp L (eqv y)) = ∑ k : Fin d, μ k * (y k) ^ 2 := fun y => by
    rw [hCoord y, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sum, Finset.sum_eq_single k (fun j _ hj => by
        rw [map_smul, hS.apply_eigenvectorBasis (n := d) rfl j]
        have h1 : inner ℝ (y k • e k) (y j • (μ j • e j)) = y k * ((y j * μ j) * inner ℝ (e k) (e j)) := by
          rw [smul_smul]; exact (real_inner_smul_left (e k) ((y j * μ j) • e j) (y k)).trans (congrArg (y k * ·) (real_inner_smul_right (e k) (e j) (y j * μ j)))
        change inner ℝ (y k • e k) (y j • (μ j • e j)) = 0
        rw [h1, e.orthonormal.2 hj.symm]; ring)
      (fun h => absurd (Finset.mem_univ k) h), map_smul, hS.apply_eigenvectorBasis (n := d) rfl k]
    have h1 : inner ℝ (y k • e k) (y k • (μ k • e k)) = y k * ((y k * μ k) * inner ℝ (e k) (e k)) := by
      rw [smul_smul]; exact (real_inner_smul_left (e k) ((y k * μ k) • e k) (y k)).trans (congrArg (y k * ·) (real_inner_smul_right (e k) (e k) (y k * μ k)))
    change inner ℝ (y k • e k) (y k • (μ k • e k)) = μ k * y k ^ 2
    rw [h1, real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow]; ring
  have hLin : ∀ y : Fin d → ℝ, inner ℝ J (eqv y) = ∑ k : Fin d, inner ℝ J (e k) * y k := fun y => by
    rw [hCoord y, inner_sum]; exact Finset.sum_congr rfl fun k _ => (real_inner_smul_right J (e k) (y k)).trans (mul_comm _ _)
  have hInt : ∀ c : ℤ, (∫ A : ZeroMean1 L, Complex.exp ((-(β / 2) * inner ℝ A (spinWaveOp L A) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (c : ℂ) * (inner ℝ J A : ℂ))) =
      ∏ k : Fin d, ∫ t : ℝ, Complex.exp ((-((β * μ k) / 2) * t ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((c : ℝ) * inner ℝ J (e k) : ℝ) : ℂ) * (t : ℂ)) := fun c => by
    rw [← hMP.integral_comp']
    have hProd : (fun y : Fin d → ℝ => Complex.exp ((-(β / 2) * inner ℝ (eqv y) (spinWaveOp L (eqv y)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (c : ℂ) * (inner ℝ J (eqv y) : ℂ))) =
        fun y => ∏ k : Fin d, Complex.exp ((-((β * μ k) / 2) * (y k) ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((c : ℝ) * inner ℝ J (e k) : ℝ) : ℂ) * (y k : ℂ)) := funext fun y => by
      rw [hQuad y, hLin y, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]
      congr 2; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hProd]
    exact integral_fintype_prod_volume_eq_prod (f := fun (k : Fin d) (t : ℝ) =>
      Complex.exp ((-((β * μ k) / 2) * t ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (((c : ℝ) * inner ℝ J (e k) : ℝ) : ℂ) * (t : ℂ)))
  unfold spinWaveWilsonExpect
  have hDen0 : (∫ A : ZeroMean1 L, Complex.exp ((-(β / 2) * inner ℝ A (spinWaveOp L A) : ℝ) : ℂ)) =
      ∏ k : Fin d, ∫ t : ℝ, Complex.exp ((-((β * μ k) / 2) * t ^ 2 : ℝ) : ℂ) := by
    have h0 := hInt 0; simp only [Int.cast_zero, zero_mul, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one] at h0; exact h0
  rw [hInt q, hDen0, ← Finset.prod_div_distrib]
  simp_rw [fun k => gaussian_1d_ratio (mul_pos hβ (hμPos k)) ((q : ℝ) * inner ℝ J (e k))]
  rw [← Complex.ofReal_prod, ← Real.exp_sum]; congr 2; unfold spinWaveGreenForm; dsimp only
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  change -(((q : ℝ) * inner ℝ J (e k)) ^ 2 / (2 * (β * μ k))) = -((q : ℝ) ^ 2 / (2 * β)) * (inner ℝ J (e k) ^ 2 / μ k)
  field_simp [hβ.ne', (hμPos k).ne']

end GaussianExpectation

end
end EverythingIsALie.LatticeGauge.U1D4SpinWave
