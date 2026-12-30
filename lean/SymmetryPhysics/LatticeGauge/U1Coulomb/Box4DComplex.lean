/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.U1D4SignedComplex

/-!
# 4D Free-Boundary Cubical Box Signed Cochain Complex

Constructs the signed cellular cochain complex on an arbitrary finite 4D cubical box
`Λ_L = ∏_{μ=0}^3 {0, ..., L_μ - 1}` with free (open) boundary conditions (in particular the
isotropic box `Λ_N = [0, N - 1]^4` when `L = fun _ => N`):

1. Box vertices `BoxVertex L`, `k`-cells `BoxCell L k`, face maps `boxFacePlus` / `boxFaceMinus`,
   and coface maps `boxCofaceBack` / `boxCofaceFwd`.
2. Signed cellular coboundary `bd R L k` (`bd_comp_bd : d_{k+1} ∘ d_k = 0`) and exact discrete
   adjoint `bdAdj R L k` (`bDot_bd_eq_bdAdj`, `bdAdj_comp_bdAdj`).
3. Uniform operator-norm bound on `d₂*`: `‖d₂* ρ‖₂² ≤ 24 ‖ρ‖₂²` (`bDot_bdAdj2_le`), giving the
   strict spectral lower bound `(d₂ d₂*)⁻¹ ≥ (1/24) I` on `ker(d₃)` uniformly in box size `L`.

Because `Λ_L` is contractible (`H²(Λ_L; ℤ) = H³(Λ_L; ℤ) = 0`), unlike the periodic 4-torus
`T⁴(N)`, there are no harmonic 2-forms or winding monopole sectors.
-/

namespace SymmetryPhysics.LatticeGauge.U1Coulomb

open scoped Real BigOperators
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave

section BoxComplex

/-- Vertices of the finite 4D cubical box `∏_{μ=0}^3 {0, ..., L μ - 1}`. -/
abbrev BoxVertex (L : Fin 4 → ℕ) := ∀ μ : Fin 4, Fin (L μ)

/-- `k`-cells of the finite 4D cubical box `Λ_L`: a `k`-direction subset `I` anchored at a vertex
`x` such that `x_μ + 1 < L μ` for every `μ ∈ I`. -/
abbrev BoxCell (L : Fin 4 → ℕ) (k : ℕ) :=
  { p : Dir k × BoxVertex L // ∀ μ ∈ p.1.1, (p.2 μ).val + 1 < L μ }

/-- `R`-valued `k`-cochains on the free-boundary 4D cubical box `Λ_L`. -/
abbrev BCochain (R : Type*) (L : Fin 4 → ℕ) (k : ℕ) := BoxCell L k → R

/-- Forward step by `+1` in coordinate `μ` inside `BoxVertex L`. -/
def boxStep {L : Fin 4 → ℕ} (x : BoxVertex L) (μ : Fin 4) (h : (x μ).val + 1 < L μ) :
    BoxVertex L :=
  Function.update x μ ⟨(x μ).val + 1, h⟩

/-- Backward step by `-1` in coordinate `μ` inside `BoxVertex L`. -/
def boxStepBack {L : Fin 4 → ℕ} (x : BoxVertex L) (μ : Fin 4) (_h : 0 < (x μ).val) :
    BoxVertex L :=
  Function.update x μ ⟨(x μ).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (x μ).isLt⟩

@[simp] lemma boxStep_self {L : Fin 4 → ℕ} (x : BoxVertex L) (μ : Fin 4)
    (h : (x μ).val + 1 < L μ) : (boxStep x μ h μ).val = (x μ).val + 1 := by
  simp [boxStep]

@[simp] lemma boxStep_ne {L : Fin 4 → ℕ} (x : BoxVertex L) {μ ν : Fin 4}
    (h : (x μ).val + 1 < L μ) (hne : ν ≠ μ) : boxStep x μ h ν = x ν := by
  simp [boxStep, hne]

@[simp] lemma boxStepBack_self {L : Fin 4 → ℕ} (x : BoxVertex L) (μ : Fin 4)
    (h : 0 < (x μ).val) : (boxStepBack x μ h μ).val = (x μ).val - 1 := by
  simp [boxStepBack]

@[simp] lemma boxStepBack_ne {L : Fin 4 → ℕ} (x : BoxVertex L) {μ ν : Fin 4}
    (h : 0 < (x μ).val) (hne : ν ≠ μ) : boxStepBack x μ h ν = x ν := by
  simp [boxStepBack, hne]

lemma boxStep_boxStepBack {L : Fin 4 → ℕ} (x : BoxVertex L) (μ : Fin 4) (h : 0 < (x μ).val) :
    boxStep (boxStepBack x μ h) μ (by rw [boxStepBack_self]; have := (x μ).isLt; omega) = x := by
  funext ρ
  by_cases hρ : ρ = μ
  · subst hρ; apply Fin.ext; rw [boxStep_self, boxStepBack_self]; omega
  · rw [boxStep_ne _ _ hρ, boxStepBack_ne _ _ hρ]

lemma boxStepBack_boxStep {L : Fin 4 → ℕ} (x : BoxVertex L) (μ : Fin 4)
    (h : (x μ).val + 1 < L μ) :
    boxStepBack (boxStep x μ h) μ (by rw [boxStep_self]; omega) = x := by
  funext ρ
  by_cases hρ : ρ = μ
  · subst hρ; apply Fin.ext; rw [boxStepBack_self, boxStep_self]; omega
  · rw [boxStepBack_ne _ _ hρ, boxStep_ne _ _ hρ]

lemma boxStep_comm {L : Fin 4 → ℕ} (x : BoxVertex L) {μ ν : Fin 4} (hne : μ ≠ ν)
    (hμ : (x μ).val + 1 < L μ) (hν : (x ν).val + 1 < L ν) :
    boxStep (boxStep x μ hμ) ν (by rw [boxStep_ne _ _ hne.symm]; exact hν) =
      boxStep (boxStep x ν hν) μ (by rw [boxStep_ne _ _ hne]; exact hμ) := by
  funext ρ
  by_cases hρμ : ρ = μ
  · subst hρμ; apply Fin.ext; rw [boxStep_ne _ _ hne, boxStep_self, boxStep_self, boxStep_ne _ _ hne]
  · by_cases hρν : ρ = ν
    · subst hρν; apply Fin.ext; rw [boxStep_self, boxStep_ne _ _ hne.symm, boxStep_ne _ _ hne.symm, boxStep_self]
    · rw [boxStep_ne _ _ hρν, boxStep_ne _ _ hρμ, boxStep_ne _ _ hρμ, boxStep_ne _ _ hρν]

/-- Positive (`+e_μ`) `k`-face of a `(k+1)`-cell `c` along `μ ∈ c.dir`. -/
def boxFacePlus {L : Fin 4 → ℕ} {k : ℕ} (c : BoxCell L (k + 1)) (μ : Fin 4)
    (hμ : μ ∈ c.1.1.1) : BoxCell L k :=
  ⟨(⟨c.1.1.1.erase μ, card_erase_of_mem c.1.1.2 hμ⟩, boxStep c.1.2 μ (c.2 μ hμ)),
    fun ν hν => by
      dsimp only at hν ⊢
      have hne : ν ≠ μ := (Finset.mem_erase.mp hν).1
      rw [boxStep_ne _ _ hne]; exact c.2 ν (Finset.mem_of_mem_erase hν)⟩

/-- Negative (`+0`) `k`-face of a `(k+1)`-cell `c` along `μ ∈ c.dir`. -/
def boxFaceMinus {L : Fin 4 → ℕ} {k : ℕ} (c : BoxCell L (k + 1)) (μ : Fin 4)
    (hμ : μ ∈ c.1.1.1) : BoxCell L k :=
  ⟨(⟨c.1.1.1.erase μ, card_erase_of_mem c.1.1.2 hμ⟩, c.1.2),
    fun ν hν => c.2 ν (Finset.mem_of_mem_erase hν)⟩

/-- Backward `(k+1)`-coface of a `k`-cell `c` along `μ ∉ c.dir` when `0 < (c.x μ).val`. -/
def boxCofaceBack {L : Fin 4 → ℕ} {k : ℕ} (c : BoxCell L k) (μ : Fin 4)
    (hμ : μ ∉ c.1.1.1) (hpos : 0 < (c.1.2 μ).val) : BoxCell L (k + 1) :=
  ⟨(⟨insert μ c.1.1.1, card_insert_of_not_mem c.1.1.2 hμ⟩, boxStepBack c.1.2 μ hpos),
    fun ν hν => by
      dsimp only at hν ⊢
      rcases Finset.mem_insert.mp hν with rfl | hν'
      · rw [boxStepBack_self]; have := (c.1.2 ν).isLt; omega
      · have hne : ν ≠ μ := fun h => hμ (h ▸ hν')
        rw [boxStepBack_ne _ _ hne]; exact c.2 ν hν'⟩

/-- Forward `(k+1)`-coface of a `k`-cell `c` along `μ ∉ c.dir` when `(c.x μ).val + 1 < L μ`. -/
def boxCofaceFwd {L : Fin 4 → ℕ} {k : ℕ} (c : BoxCell L k) (μ : Fin 4)
    (hμ : μ ∉ c.1.1.1) (hlt : (c.1.2 μ).val + 1 < L μ) : BoxCell L (k + 1) :=
  ⟨(⟨insert μ c.1.1.1, card_insert_of_not_mem c.1.1.2 hμ⟩, c.1.2),
    fun ν hν => by
      rcases Finset.mem_insert.mp hν with rfl | hν'
      · exact hlt
      · exact c.2 ν hν'⟩

/-- Signed cellular coboundary `d_k : BCochain R L k →ₗ[R] BCochain R L (k + 1)` on `Λ_L`. -/
def bd (R : Type*) [CommRing R] (L : Fin 4 → ℕ) (k : ℕ) :
    BCochain R L k →ₗ[R] BCochain R L (k + 1) where
  toFun ω c :=
    ∑ μ : Fin 4, if h : μ ∈ c.1.1.1 then
      (orientSign μ c.1.1.1 : R) * (ω (boxFacePlus c μ h) - ω (boxFaceMinus c μ h)) else 0
  map_add' ω₁ ω₂ := by
    ext c; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> ring
  map_smul' r ω := by
    ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> ring

/-- Exact nilpotency `d_{k+1} ∘ d_k = 0` on the free-boundary 4D cubical box `Λ_L`. -/
theorem bd_comp_bd (R : Type*) [CommRing R] (L : Fin 4 → ℕ) (k : ℕ) (ω : BCochain R L k) :
    bd R L (k + 1) (bd R L k ω) = 0 := by
  ext c
  simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  let F : Fin 4 → Fin 4 → R := fun μ ν =>
    if hμ : μ ∈ c.1.1.1 then
      if hν : ν ∈ (boxFacePlus c μ hμ).1.1.1 then
        (orientSign μ c.1.1.1 : R) * (orientSign ν (c.1.1.1.erase μ) : R) *
          ((ω (boxFacePlus (boxFacePlus c μ hμ) ν hν) -
            ω (boxFaceMinus (boxFacePlus c μ hμ) ν hν)) -
           (ω (boxFacePlus (boxFaceMinus c μ hμ) ν hν) -
            ω (boxFaceMinus (boxFaceMinus c μ hμ) ν hν)))
      else 0
    else 0
  have hExp : (∑ μ : Fin 4, if hμ : μ ∈ c.1.1.1 then (orientSign μ c.1.1.1 : R) *
      ((∑ ν : Fin 4, if hν : ν ∈ (boxFacePlus c μ hμ).1.1.1 then
          (orientSign ν (boxFacePlus c μ hμ).1.1.1 : R) *
            (ω (boxFacePlus (boxFacePlus c μ hμ) ν hν) - ω (boxFaceMinus (boxFacePlus c μ hμ) ν hν))
        else 0) -
       (∑ ν : Fin 4, if hν : ν ∈ (boxFaceMinus c μ hμ).1.1.1 then
          (orientSign ν (boxFaceMinus c μ hμ).1.1.1 : R) *
            (ω (boxFacePlus (boxFaceMinus c μ hμ) ν hν) - ω (boxFaceMinus (boxFaceMinus c μ hμ) ν hν))
        else 0)) else 0) = ∑ p : Fin 4 × Fin 4, F p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun μ _ => ?_
    dsimp only [F]
    split_ifs with hμ
    · rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      by_cases hν : ν ∈ c.1.1.1.erase μ
      · have hνp : ν ∈ (boxFacePlus c μ hμ).1.1.1 := hν
        have hνm : ν ∈ (boxFaceMinus c μ hμ).1.1.1 := hν
        rw [dif_pos hνp, dif_pos hνm, dif_pos hνp]
        change (orientSign μ c.1.1.1 : R) *
            ((orientSign ν (c.1.1.1.erase μ) : R) *
              (ω (boxFacePlus (boxFacePlus c μ hμ) ν hνp) - ω (boxFaceMinus (boxFacePlus c μ hμ) ν hνp)) -
             (orientSign ν (c.1.1.1.erase μ) : R) *
              (ω (boxFacePlus (boxFaceMinus c μ hμ) ν hνm) - ω (boxFaceMinus (boxFaceMinus c μ hμ) ν hνm))) = _
        ring
      · have hνp : ν ∉ (boxFacePlus c μ hμ).1.1.1 := hν
        have hνm : ν ∉ (boxFaceMinus c μ hμ).1.1.1 := hν
        rw [dif_neg hνp, dif_neg hνm, dif_neg hνp]; ring
    · simp
  rw [hExp]
  have hAnti : ∀ μ ν : Fin 4, F μ ν + F ν μ = 0 := fun μ ν => by
    dsimp only [F]
    by_cases hμ : μ ∈ c.1.1.1 <;> by_cases hν : ν ∈ c.1.1.1
    · by_cases hEq : μ = ν
      · subst hEq; simp [boxFacePlus, hμ]
      · have hν' : ν ∈ (boxFacePlus c μ hμ).1.1.1 := Finset.mem_erase.mpr ⟨Ne.symm hEq, hν⟩
        have hμ' : μ ∈ (boxFacePlus c ν hν).1.1.1 := Finset.mem_erase.mpr ⟨hEq, hμ⟩
        rw [dif_pos hμ, dif_pos hν', dif_pos hν, dif_pos hμ']
        have hPP : boxFacePlus (boxFacePlus c μ hμ) ν hν' = boxFacePlus (boxFacePlus c ν hν) μ hμ' := by
          apply Subtype.ext; apply Prod.ext
          · exact Subtype.ext Finset.erase_right_comm
          · exact boxStep_comm c.1.2 hEq (c.2 μ hμ) (c.2 ν hν)
        have hPM : boxFaceMinus (boxFacePlus c μ hμ) ν hν' = boxFacePlus (boxFaceMinus c ν hν) μ hμ' := by
          apply Subtype.ext; apply Prod.ext
          · exact Subtype.ext Finset.erase_right_comm
          · rfl
        have hMP : boxFacePlus (boxFaceMinus c μ hμ) ν hν' = boxFaceMinus (boxFacePlus c ν hν) μ hμ' := by
          apply Subtype.ext; apply Prod.ext
          · exact Subtype.ext Finset.erase_right_comm
          · rfl
        have hMM : boxFaceMinus (boxFaceMinus c μ hμ) ν hν' = boxFaceMinus (boxFaceMinus c ν hν) μ hμ' := by
          apply Subtype.ext; apply Prod.ext
          · exact Subtype.ext Finset.erase_right_comm
          · rfl
        rw [hPP, hPM, hMP, hMM]
        have hSign : (orientSign μ c.1.1.1 : R) * (orientSign ν (c.1.1.1.erase μ) : R) +
            (orientSign ν c.1.1.1 : R) * (orientSign μ (c.1.1.1.erase ν) : R) = 0 := by
          have h := congrArg (Int.cast (R := R)) (orientSign_anticomm hEq hμ hν)
          push_cast at h; exact h
        linear_combination (ω (boxFacePlus (boxFacePlus c ν hν) μ hμ') -
          ω (boxFacePlus (boxFaceMinus c ν hν) μ hμ') -
          ω (boxFaceMinus (boxFacePlus c ν hν) μ hμ') +
          ω (boxFaceMinus (boxFaceMinus c ν hν) μ hμ')) * hSign
    · simp [boxFacePlus, hμ, hν]
    · simp [boxFacePlus, hμ, hν]
    · simp [hμ, hν]
  have hDiag : ∀ μ : Fin 4, F μ μ = 0 := fun μ => by
    dsimp only [F]; split_ifs with h1 h2
    · exact absurd rfl (Finset.mem_erase.mp h2).1
    · rfl
    · rfl
  let Slt := (Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1 < p.2
  let Sgt := (Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p => p.2 < p.1
  let Seq := (Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1 = p.2
  have hPart : (Finset.univ : Finset (Fin 4 × Fin 4)) = Slt ∪ (Sgt ∪ Seq) := by
    ext ⟨a, b⟩; simp only [Slt, Sgt, Seq, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hD1 : Disjoint Slt (Sgt ∪ Seq) := Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by
    simp only [Slt, Sgt, Seq, Finset.mem_filter, Finset.mem_union] at h1 h2; omega
  have hD2 : Disjoint Sgt Seq := Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by
    simp only [Sgt, Seq, Finset.mem_filter] at h1 h2; omega
  have hSwap : ∑ p ∈ Sgt, F p.1 p.2 = ∑ p ∈ Slt, F p.2 p.1 :=
    Finset.sum_nbij' Prod.swap Prod.swap (fun p hp => by simp [Slt, Sgt] at hp ⊢; exact hp)
      (fun p hp => by simp [Slt, Sgt] at hp ⊢; exact hp) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hSeqZero : ∑ p ∈ Seq, F p.1 p.2 = 0 := Finset.sum_eq_zero fun p hp => by
    rw [(Finset.mem_filter.mp hp).2]; exact hDiag p.2
  rw [hPart, Finset.sum_union hD1, Finset.sum_union hD2, hSwap, hSeqZero, add_zero, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun p _ => hAnti p.1 p.2

/-- Exact discrete adjoint (codifferential) `d_k* : BCochain R L (k + 1) →ₗ[R] BCochain R L k` on `Λ_L`. -/
def bdAdj (R : Type*) [CommRing R] (L : Fin 4 → ℕ) (k : ℕ) :
    BCochain R L (k + 1) →ₗ[R] BCochain R L k where
  toFun η c :=
    ∑ μ : Fin 4, if h : μ ∉ c.1.1.1 then
      (orientSign μ (insert μ c.1.1.1) : R) *
        ((if hpos : 0 < (c.1.2 μ).val then η (boxCofaceBack c μ h hpos) else 0) -
         (if hlt : (c.1.2 μ).val + 1 < L μ then η (boxCofaceFwd c μ h hlt) else 0)) else 0
  map_add' η₁ η₂ := by
    ext c; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> ring
  map_smul' r η := by
    ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> ring

/-- Standard cochain dot product `⟨α, β⟩ = ∑_c α(c) β(c)` on `Λ_L`. -/
def bDot (R : Type*) [CommRing R] {L : Fin 4 → ℕ} {k : ℕ} (α β : BCochain R L k) : R :=
  ∑ c : BoxCell L k, α c * β c

lemma bDot_comm (R : Type*) [CommRing R] {L : Fin 4 → ℕ} {k : ℕ} (α β : BCochain R L k) :
    bDot R α β = bDot R β α :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma bDot_add_left (R : Type*) [CommRing R] {L : Fin 4 → ℕ} {k : ℕ} (α₁ α₂ β : BCochain R L k) :
    bDot R (α₁ + α₂) β = bDot R α₁ β + bDot R α₂ β := by
  unfold bDot; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma bDot_add_right (R : Type*) [CommRing R] {L : Fin 4 → ℕ} {k : ℕ} (α β₁ β₂ : BCochain R L k) :
    bDot R α (β₁ + β₂) = bDot R α β₁ + bDot R α β₂ := by
  unfold bDot; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma bDot_smul_left (R : Type*) [CommRing R] {L : Fin 4 → ℕ} {k : ℕ} (r : R) (α β : BCochain R L k) :
    bDot R (r • α) β = r * bDot R α β := by
  unfold bDot; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

lemma bDot_smul_right (R : Type*) [CommRing R] {L : Fin 4 → ℕ} {k : ℕ} (r : R) (α β : BCochain R L k) :
    bDot R α (r • β) = r * bDot R α β := by
  rw [bDot_comm, bDot_smul_left, bDot_comm]

lemma bDot_nonneg {L : Fin 4 → ℕ} {k : ℕ} (α : BCochain ℝ L k) : 0 ≤ bDot ℝ α α :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma bDot_self_eq_sum_sq {L : Fin 4 → ℕ} {k : ℕ} (α : BCochain ℝ L k) :
    bDot ℝ α α = ∑ c : BoxCell L k, (α c) ^ 2 :=
  Finset.sum_congr rfl fun _ _ => (sq _).symm

/-- Exact bijection between `+e_μ` faces of `(k+1)`-cells containing `μ` and `k`-cells missing `μ`
with `0 < (x μ).val`. -/
lemma sum_boxFacePlus_eq_sum_boxCofaceBack {M : Type*} [AddCommMonoid M]
    {L : Fin 4 → ℕ} {k : ℕ} (μ : Fin 4)
    (F : BoxCell L (k + 1) → BoxCell L k → M) :
    (∑ c : BoxCell L (k + 1), if h : μ ∈ c.1.1.1 then F c (boxFacePlus c μ h) else 0) =
      ∑ d : BoxCell L k, if h : μ ∉ d.1.1.1 then
        if hpos : 0 < (d.1.2 μ).val then F (boxCofaceBack d μ h hpos) d else 0 else 0 := by
  classical
  let S₁ := (Finset.univ : Finset (BoxCell L (k + 1))).filter (fun c => μ ∈ c.1.1.1)
  let S₂ := (Finset.univ : Finset (BoxCell L k)).filter (fun d => μ ∉ d.1.1.1 ∧ 0 < (d.1.2 μ).val)
  have hL : (∑ c : BoxCell L (k + 1), if h : μ ∈ c.1.1.1 then F c (boxFacePlus c μ h) else 0) =
      ∑ c ∈ S₁, if h : μ ∈ c.1.1.1 then F c (boxFacePlus c μ h) else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun c _ => ?_; split_ifs <;> rfl
  have hR : (∑ d : BoxCell L k, if h : μ ∉ d.1.1.1 then
        if hpos : 0 < (d.1.2 μ).val then F (boxCofaceBack d μ h hpos) d else 0 else 0) =
      ∑ d ∈ S₂, if h : μ ∉ d.1.1.1 then
        if hpos : 0 < (d.1.2 μ).val then F (boxCofaceBack d μ h hpos) d else 0 else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ => ?_; split_ifs <;> simp_all
  rw [hL, hR]
  by_cases hNe : S₁.Nonempty
  · obtain ⟨c₀, hc₀⟩ := hNe
    have hμ₀ : μ ∈ c₀.1.1.1 := (Finset.mem_filter.mp hc₀).2
    let d₀ : BoxCell L k := boxFacePlus c₀ μ hμ₀
    refine Finset.sum_nbij'
      (fun c => if h : μ ∈ c.1.1.1 then boxFacePlus c μ h else d₀)
      (fun d => if h : μ ∉ d.1.1.1 ∧ 0 < (d.1.2 μ).val then boxCofaceBack d μ h.1 h.2 else c₀)
      ?_ ?_ ?_ ?_ ?_
    · intro c hc
      have hμ : μ ∈ c.1.1.1 := (Finset.mem_filter.mp hc).2
      simp only [dif_pos hμ, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Finset.notMem_erase μ c.1.1.1, ?_⟩
      change 0 < (boxStep c.1.2 μ (c.2 μ hμ) μ).val
      rw [boxStep_self]; omega
    · intro d hd
      have hdm := (Finset.mem_filter.mp hd).2
      simp only [dif_pos hdm, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_insert_self μ d.1.1.1
    · intro c hc
      have hμ : μ ∈ c.1.1.1 := (Finset.mem_filter.mp hc).2
      have hdm : μ ∉ (boxFacePlus c μ hμ).1.1.1 ∧ 0 < ((boxFacePlus c μ hμ).1.2 μ).val :=
        ⟨Finset.notMem_erase μ c.1.1.1, by change 0 < (boxStep c.1.2 μ (c.2 μ hμ) μ).val; rw [boxStep_self]; omega⟩
      simp only [dif_pos hμ, dif_pos hdm]
      apply Subtype.ext; apply Prod.ext
      · exact Subtype.ext (Finset.insert_erase hμ)
      · exact boxStepBack_boxStep c.1.2 μ (c.2 μ hμ)
    · intro d hd
      have hdm := (Finset.mem_filter.mp hd).2
      have hμ : μ ∈ (boxCofaceBack d μ hdm.1 hdm.2).1.1.1 := Finset.mem_insert_self μ d.1.1.1
      simp only [dif_pos hdm, dif_pos hμ]
      apply Subtype.ext; apply Prod.ext
      · exact Subtype.ext (Finset.erase_insert hdm.1)
      · exact boxStep_boxStepBack d.1.2 μ hdm.2
    · intro c hc
      have hμ : μ ∈ c.1.1.1 := (Finset.mem_filter.mp hc).2
      have hnot : μ ∉ (boxFacePlus c μ hμ).1.1.1 := Finset.notMem_erase μ c.1.1.1
      have hpos : 0 < ((boxFacePlus c μ hμ).1.2 μ).val := by
        change 0 < (boxStep c.1.2 μ (c.2 μ hμ) μ).val; rw [boxStep_self]; omega
      simp only [dif_pos hμ, dif_pos hnot, dif_pos hpos]
      have hEq : boxCofaceBack (boxFacePlus c μ hμ) μ hnot hpos = c := by
        apply Subtype.ext; apply Prod.ext
        · exact Subtype.ext (Finset.insert_erase hμ)
        · exact boxStepBack_boxStep c.1.2 μ (c.2 μ hμ)
      rw [hEq]
  · have hE1 : S₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNe
    have hE2 : S₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun d hd => by
      have hdm := (Finset.mem_filter.mp hd).2
      have hm : boxCofaceBack d μ hdm.1 hdm.2 ∈ S₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self μ d.1.1.1⟩
      rw [hE1] at hm; exact Finset.notMem_empty _ hm
    rw [hE1, hE2, Finset.sum_empty, Finset.sum_empty]

/-- Exact bijection between `+0` faces of `(k+1)`-cells containing `μ` and `k`-cells missing `μ`
with `(x μ).val + 1 < L μ`. -/
lemma sum_boxFaceMinus_eq_sum_boxCofaceFwd {M : Type*} [AddCommMonoid M]
    {L : Fin 4 → ℕ} {k : ℕ} (μ : Fin 4)
    (F : BoxCell L (k + 1) → BoxCell L k → M) :
    (∑ c : BoxCell L (k + 1), if h : μ ∈ c.1.1.1 then F c (boxFaceMinus c μ h) else 0) =
      ∑ d : BoxCell L k, if h : μ ∉ d.1.1.1 then
        if hlt : (d.1.2 μ).val + 1 < L μ then F (boxCofaceFwd d μ h hlt) d else 0 else 0 := by
  classical
  let S₁ := (Finset.univ : Finset (BoxCell L (k + 1))).filter (fun c => μ ∈ c.1.1.1)
  let S₂ := (Finset.univ : Finset (BoxCell L k)).filter (fun d => μ ∉ d.1.1.1 ∧ (d.1.2 μ).val + 1 < L μ)
  have hL : (∑ c : BoxCell L (k + 1), if h : μ ∈ c.1.1.1 then F c (boxFaceMinus c μ h) else 0) =
      ∑ c ∈ S₁, if h : μ ∈ c.1.1.1 then F c (boxFaceMinus c μ h) else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun c _ => ?_; split_ifs <;> rfl
  have hR : (∑ d : BoxCell L k, if h : μ ∉ d.1.1.1 then
        if hlt : (d.1.2 μ).val + 1 < L μ then F (boxCofaceFwd d μ h hlt) d else 0 else 0) =
      ∑ d ∈ S₂, if h : μ ∉ d.1.1.1 then
        if hlt : (d.1.2 μ).val + 1 < L μ then F (boxCofaceFwd d μ h hlt) d else 0 else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ => ?_; split_ifs <;> simp_all
  rw [hL, hR]
  by_cases hNe : S₁.Nonempty
  · obtain ⟨c₀, hc₀⟩ := hNe
    have hμ₀ : μ ∈ c₀.1.1.1 := (Finset.mem_filter.mp hc₀).2
    let d₀ : BoxCell L k := boxFaceMinus c₀ μ hμ₀
    refine Finset.sum_nbij'
      (fun c => if h : μ ∈ c.1.1.1 then boxFaceMinus c μ h else d₀)
      (fun d => if h : μ ∉ d.1.1.1 ∧ (d.1.2 μ).val + 1 < L μ then boxCofaceFwd d μ h.1 h.2 else c₀)
      ?_ ?_ ?_ ?_ ?_
    · intro c hc
      have hμ : μ ∈ c.1.1.1 := (Finset.mem_filter.mp hc).2
      simp only [dif_pos hμ, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.notMem_erase μ c.1.1.1, c.2 μ hμ⟩
    · intro d hd
      have hdm := (Finset.mem_filter.mp hd).2
      simp only [dif_pos hdm, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_insert_self μ d.1.1.1
    · intro c hc
      have hμ : μ ∈ c.1.1.1 := (Finset.mem_filter.mp hc).2
      have hdm : μ ∉ (boxFaceMinus c μ hμ).1.1.1 ∧ ((boxFaceMinus c μ hμ).1.2 μ).val + 1 < L μ :=
        ⟨Finset.notMem_erase μ c.1.1.1, c.2 μ hμ⟩
      simp only [dif_pos hμ, dif_pos hdm]
      exact Subtype.ext (Prod.ext (Subtype.ext (Finset.insert_erase hμ)) rfl)
    · intro d hd
      have hdm := (Finset.mem_filter.mp hd).2
      have hμ : μ ∈ (boxCofaceFwd d μ hdm.1 hdm.2).1.1.1 := Finset.mem_insert_self μ d.1.1.1
      simp only [dif_pos hdm, dif_pos hμ]
      exact Subtype.ext (Prod.ext (Subtype.ext (Finset.erase_insert hdm.1)) rfl)
    · intro c hc
      have hμ : μ ∈ c.1.1.1 := (Finset.mem_filter.mp hc).2
      have hnot : μ ∉ (boxFaceMinus c μ hμ).1.1.1 := Finset.notMem_erase μ c.1.1.1
      have hlt : ((boxFaceMinus c μ hμ).1.2 μ).val + 1 < L μ := c.2 μ hμ
      simp only [dif_pos hμ, dif_pos hnot, dif_pos hlt]
      have hEq : boxCofaceFwd (boxFaceMinus c μ hμ) μ hnot hlt = c :=
        Subtype.ext (Prod.ext (Subtype.ext (Finset.insert_erase hμ)) rfl)
      rw [hEq]
  · have hE1 : S₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNe
    have hE2 : S₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun d hd => by
      have hdm := (Finset.mem_filter.mp hd).2
      have hm : boxCofaceFwd d μ hdm.1 hdm.2 ∈ S₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self μ d.1.1.1⟩
      rw [hE1] at hm; exact Finset.notMem_empty _ hm
    rw [hE1, hE2, Finset.sum_empty, Finset.sum_empty]

/-- Exact discrete integration by parts `⟨d_k α, β⟩ = ⟨α, d_k* β⟩` on `Λ_L`. -/
theorem bDot_bd_eq_bdAdj (R : Type*) [CommRing R] {L : Fin 4 → ℕ} {k : ℕ}
    (α : BCochain R L k) (β : BCochain R L (k + 1)) :
    bDot R (bd R L k α) β = bDot R α (bdAdj R L k β) := by
  unfold bDot
  simp only [bd, bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hSplitL : (∑ c : BoxCell L (k + 1),
      (if h : μ ∈ c.1.1.1 then (orientSign μ c.1.1.1 : R) * (α (boxFacePlus c μ h) - α (boxFaceMinus c μ h)) else 0) * β c) =
      (∑ c : BoxCell L (k + 1), if h : μ ∈ c.1.1.1 then (orientSign μ c.1.1.1 : R) * α (boxFacePlus c μ h) * β c else 0) -
      (∑ c : BoxCell L (k + 1), if h : μ ∈ c.1.1.1 then (orientSign μ c.1.1.1 : R) * α (boxFaceMinus c μ h) * β c else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun c _ => ?_; split_ifs <;> ring
  have hSplitR : (∑ d : BoxCell L k, α d * (if h : μ ∉ d.1.1.1 then
      (orientSign μ (insert μ d.1.1.1) : R) *
        ((if hpos : 0 < (d.1.2 μ).val then β (boxCofaceBack d μ h hpos) else 0) -
         (if hlt : (d.1.2 μ).val + 1 < L μ then β (boxCofaceFwd d μ h hlt) else 0)) else 0)) =
      (∑ d : BoxCell L k, if h : μ ∉ d.1.1.1 then
        if hpos : 0 < (d.1.2 μ).val then (orientSign μ (insert μ d.1.1.1) : R) * α d * β (boxCofaceBack d μ h hpos) else 0 else 0) -
      (∑ d : BoxCell L k, if h : μ ∉ d.1.1.1 then
        if hlt : (d.1.2 μ).val + 1 < L μ then (orientSign μ (insert μ d.1.1.1) : R) * α d * β (boxCofaceFwd d μ h hlt) else 0 else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun d _ => ?_; split_ifs <;> ring
  rw [hSplitL, hSplitR]
  congr 1
  · exact sum_boxFacePlus_eq_sum_boxCofaceBack μ (fun c d => (orientSign μ c.1.1.1 : R) * α d * β c)
  · exact sum_boxFaceMinus_eq_sum_boxCofaceFwd μ (fun c d => (orientSign μ c.1.1.1 : R) * α d * β c)

/-- Exact nilpotency of the codifferential `d_k* ∘ d_{k+1}* = 0` on `Λ_L`. -/
theorem bdAdj_comp_bdAdj (R : Type*) [CommRing R] {L : Fin 4 → ℕ} {k : ℕ}
    (β : BCochain R L (k + 2)) : bdAdj R L k (bdAdj R L (k + 1) β) = 0 := by
  classical ext c
  have h := bDot_bd_eq_bdAdj R (Pi.single c (1 : R)) (bdAdj R L (k + 1) β)
  rw [← bDot_bd_eq_bdAdj, bd_comp_bd] at h
  have hL : bDot R (0 : BCochain R L (k + 2)) β = 0 := by unfold bDot; simp
  have hR : bDot R (Pi.single c (1 : R)) (bdAdj R L k (bdAdj R L (k + 1) β)) =
      bdAdj R L k (bdAdj R L (k + 1) β) c := by unfold bDot; simp [Pi.single_apply]
  rw [hL, hR] at h; exact h.symm

/-- Uniform operator-norm bound `‖d₂* ρ‖₂² ≤ 24 ‖ρ‖₂²` on any free-boundary 4D box `Λ_L`.
This immediately yields `(d₂ d₂*)⁻¹ ≥ (1/24) I` on `ker(d₃)` uniformly in box size `L`. -/
theorem bDot_bdAdj2_le {L : Fin 4 → ℕ} (ρ : BCochain ℝ L 3) :
    bDot ℝ (bdAdj ℝ L 2 ρ) (bdAdj ℝ L 2 ρ) ≤ 24 * bDot ℝ ρ ρ := by
  have hPt : ∀ d : BoxCell L 2, (bdAdj ℝ L 2 ρ d) ^ 2 ≤
      4 * ∑ μ : Fin 4, if h : μ ∉ d.1.1.1 then
        (if hpos : 0 < (d.1.2 μ).val then (ρ (boxCofaceBack d μ h hpos)) ^ 2 else 0) +
        (if hlt : (d.1.2 μ).val + 1 < L μ then (ρ (boxCofaceFwd d μ h hlt)) ^ 2 else 0) else 0 := fun d => by
    let S : Finset (Fin 4) := (Finset.univ : Finset (Fin 4)).filter (fun μ => μ ∉ d.1.1.1)
    have hCardS : S.card = 2 := by
      have hEq : S = d.1.1.1ᶜ := by ext μ; simp [S]
      rw [hEq, Finset.card_compl, Fintype.card_fin, d.1.1.2]
    let f : Fin 4 → ℝ := fun μ =>
      if h : μ ∉ d.1.1.1 then
        (orientSign μ (insert μ d.1.1.1) : ℝ) *
          ((if hpos : 0 < (d.1.2 μ).val then ρ (boxCofaceBack d μ h hpos) else 0) -
           (if hlt : (d.1.2 μ).val + 1 < L μ then ρ (boxCofaceFwd d μ h hlt) else 0)) else 0
    have hVal : bdAdj ℝ L 2 ρ d = ∑ μ ∈ S, f μ := by
      simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk, S, f, Finset.sum_filter]
      refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> rfl
    have hCS : (∑ μ ∈ S, f μ) ^ 2 ≤ 2 * ∑ μ ∈ S, (f μ) ^ 2 := by
      rcases Finset.card_eq_two.mp hCardS with ⟨μ₁, μ₂, hne, hEq⟩
      rw [hEq, Finset.sum_pair hne, Finset.sum_pair hne]
      nlinarith [sq_nonneg (f μ₁ - f μ₂)]
    have hSqF : ∀ μ ∈ S, (f μ) ^ 2 ≤
        2 * (if h : μ ∉ d.1.1.1 then
          (if hpos : 0 < (d.1.2 μ).val then (ρ (boxCofaceBack d μ h hpos)) ^ 2 else 0) +
          (if hlt : (d.1.2 μ).val + 1 < L μ then (ρ (boxCofaceFwd d μ h hlt)) ^ 2 else 0) else 0) := fun μ hμ => by
      have hnot : μ ∉ d.1.1.1 := (Finset.mem_filter.mp hμ).2
      dsimp only [f]; rw [dif_pos hnot, dif_pos hnot, mul_pow]
      have hSign : ((orientSign μ (insert μ d.1.1.1) : ℝ)) ^ 2 = 1 := by
        have h := congrArg (Int.cast (R := ℝ)) (orientSign_sq μ (insert μ d.1.1.1))
        push_cast at h; rw [sq]; exact h
      rw [hSign, one_mul]
      set a : ℝ := if hpos : 0 < (d.1.2 μ).val then ρ (boxCofaceBack d μ hnot hpos) else 0
      set b : ℝ := if hlt : (d.1.2 μ).val + 1 < L μ then ρ (boxCofaceFwd d μ hnot hlt) else 0
      have ha2 : a ^ 2 = if hpos : 0 < (d.1.2 μ).val then (ρ (boxCofaceBack d μ hnot hpos)) ^ 2 else 0 := by
        dsimp only [a]; split_ifs <;> simp
      have hb2 : b ^ 2 = if hlt : (d.1.2 μ).val + 1 < L μ then (ρ (boxCofaceFwd d μ hnot hlt)) ^ 2 else 0 := by
        dsimp only [b]; split_ifs <;> simp
      rw [← ha2, ← hb2]; nlinarith [sq_nonneg (a + b)]
    calc (bdAdj ℝ L 2 ρ d) ^ 2 = (∑ μ ∈ S, f μ) ^ 2 := by rw [hVal]
      _ ≤ 2 * ∑ μ ∈ S, (f μ) ^ 2 := hCS
      _ ≤ 2 * ∑ μ ∈ S, 2 * (if h : μ ∉ d.1.1.1 then
            (if hpos : 0 < (d.1.2 μ).val then (ρ (boxCofaceBack d μ h hpos)) ^ 2 else 0) +
            (if hlt : (d.1.2 μ).val + 1 < L μ then (ρ (boxCofaceFwd d μ h hlt)) ^ 2 else 0) else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hSqF) (by norm_num)
      _ = 4 * ∑ μ ∈ S, (if h : μ ∉ d.1.1.1 then
            (if hpos : 0 < (d.1.2 μ).val then (ρ (boxCofaceBack d μ h hpos)) ^ 2 else 0) +
            (if hlt : (d.1.2 μ).val + 1 < L μ then (ρ (boxCofaceFwd d μ h hlt)) ^ 2 else 0) else 0) := by
          rw [← Finset.mul_sum]; ring
      _ = 4 * ∑ μ : Fin 4, if h : μ ∉ d.1.1.1 then
            (if hpos : 0 < (d.1.2 μ).val then (ρ (boxCofaceBack d μ h hpos)) ^ 2 else 0) +
            (if hlt : (d.1.2 μ).val + 1 < L μ then (ρ (boxCofaceFwd d μ h hlt)) ^ 2 else 0) else 0 := by
          congr 1; simp only [S, Finset.sum_filter]
          refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> rfl
  have hSumEq : (∑ d : BoxCell L 2, ∑ μ : Fin 4, if h : μ ∉ d.1.1.1 then
      (if hpos : 0 < (d.1.2 μ).val then (ρ (boxCofaceBack d μ h hpos)) ^ 2 else 0) +
      (if hlt : (d.1.2 μ).val + 1 < L μ then (ρ (boxCofaceFwd d μ h hlt)) ^ 2 else 0) else 0) =
      6 * ∑ c : BoxCell L 3, (ρ c) ^ 2 := by
    rw [Finset.sum_comm]
    have hSplit : ∀ μ : Fin 4,
        (∑ d : BoxCell L 2, if h : μ ∉ d.1.1.1 then
          (if hpos : 0 < (d.1.2 μ).val then (ρ (boxCofaceBack d μ h hpos)) ^ 2 else 0) +
          (if hlt : (d.1.2 μ).val + 1 < L μ then (ρ (boxCofaceFwd d μ h hlt)) ^ 2 else 0) else 0) =
        2 * ∑ c : BoxCell L 3, if μ ∈ c.1.1.1 then (ρ c) ^ 2 else 0 := fun μ => by
      have hAdd : (∑ d : BoxCell L 2, if h : μ ∉ d.1.1.1 then
          (if hpos : 0 < (d.1.2 μ).val then (ρ (boxCofaceBack d μ h hpos)) ^ 2 else 0) +
          (if hlt : (d.1.2 μ).val + 1 < L μ then (ρ (boxCofaceFwd d μ h hlt)) ^ 2 else 0) else 0) =
          (∑ d : BoxCell L 2, if h : μ ∉ d.1.1.1 then
            if hpos : 0 < (d.1.2 μ).val then (ρ (boxCofaceBack d μ h hpos)) ^ 2 else 0 else 0) +
          (∑ d : BoxCell L 2, if h : μ ∉ d.1.1.1 then
            if hlt : (d.1.2 μ).val + 1 < L μ then (ρ (boxCofaceFwd d μ h hlt)) ^ 2 else 0 else 0) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun d _ => ?_; split_ifs <;> ring
      rw [hAdd, ← sum_boxFacePlus_eq_sum_boxCofaceBack μ (fun c _ => (ρ c) ^ 2),
        ← sum_boxFaceMinus_eq_sum_boxCofaceFwd μ (fun c _ => (ρ c) ^ 2), two_mul]
      simp only [dite_eq_ite]
    simp_rw [hSplit, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hCount : ∀ c : BoxCell L 3, ∑ μ : Fin 4, (if μ ∈ c.1.1.1 then (ρ c) ^ 2 else 0) = 3 * (ρ c) ^ 2 := fun c => by
      rw [← Finset.sum_filter, show (Finset.univ : Finset (Fin 4)).filter (fun μ => μ ∈ c.1.1.1) = c.1.1.1 by
        ext μ; simp, Finset.sum_const, c.1.1.2, nsmul_eq_mul]; norm_num
    simp_rw [hCount, ← Finset.mul_sum]; ring
  rw [bDot_self_eq_sum_sq, bDot_self_eq_sum_sq]
  calc ∑ d : BoxCell L 2, (bdAdj ℝ L 2 ρ d) ^ 2
      ≤ ∑ d : BoxCell L 2, 4 * ∑ μ : Fin 4, if h : μ ∉ d.1.1.1 then
          (if hpos : 0 < (d.1.2 μ).val then (ρ (boxCofaceBack d μ h hpos)) ^ 2 else 0) +
          (if hlt : (d.1.2 μ).val + 1 < L μ then (ρ (boxCofaceFwd d μ h hlt)) ^ 2 else 0) else 0 :=
        Finset.sum_le_sum fun d _ => hPt d
    _ = 4 * ∑ d : BoxCell L 2, ∑ μ : Fin 4, if h : μ ∉ d.1.1.1 then
          (if hpos : 0 < (d.1.2 μ).val then (ρ (boxCofaceBack d μ h hpos)) ^ 2 else 0) +
          (if hlt : (d.1.2 μ).val + 1 < L μ then (ρ (boxCofaceFwd d μ h hlt)) ^ 2 else 0) else 0 :=
        (Finset.mul_sum _ _ _).symm
    _ = 24 * ∑ c : BoxCell L 3, (ρ c) ^ 2 := by rw [hSumEq]; ring

end BoxComplex

end SymmetryPhysics.LatticeGauge.U1Coulomb
