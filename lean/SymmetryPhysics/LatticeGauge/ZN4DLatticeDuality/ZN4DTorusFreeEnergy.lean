/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality.ZN4DFreeEnergyDuality

/-!
# Periodic 4-Torus `T⁴(L)` Free-Energy Convergence, Twisted Sectors & Exact Self-Duality

Completes the periodic-torus thermodynamic analysis for 4D `ℤ_N` (`N ≥ 1`) Villain lattice gauge
theory on `T⁴(L)` (`V(L) = ∏_μ L_μ` sites):

1. **Twisted-Sector Cohomology Invariance & Exact Finite-Torus Fourier Expansion:**
   - `znTorusZ_twist_coboundary_inv`: `Z_{T⁴}(L, N, β, t + d₁ η) = Z_{T⁴}(L, N, β, t)`, showing that
     the twisted partition function depends only on the cohomology class of the background 2-form
     twist `t`.
   - `znTorusZ_fourier_expansion`: exact all-`N`, all-`β` Fourier representation of `Z_{T⁴}(L, N, β, t)`
     as a sum over coclosed dual 2-cochains `r ∈ ker(d₁*)` weighted by `znVillainWeight N (znDualBeta N β)`.
2. **Exact Periodic-Torus vs. Box Boundary Sandwich (`znTorusZ_box_sandwich`):**
   Sandwiches `Z_{T⁴}(L, N, β, 0)` between `znColdDualZ (L - 1) N β` and `znFreeZ L N β` up to
   explicit boundary-surface factors of order `exp(O(V(L) / min_μ L_μ))`.
3. **Infinite-Volume Periodic-Torus Free Energy & Self-Duality (`tendsto_znTorusZ_freeEnergy`,
   `tendsto_znTorusZ_freeEnergy_self_duality`):**
   For every `N ≥ 1`, `β > 0`, and growing 4-torus sequence `LSeq k μ → ∞`:
   - `Real.log (znTorusZ (LSeq k) N β 0) / V(LSeq k) → znFreeEnergy N β`,
   - `Real.log (znTorusZ (LSeq k) N β 0) / V(LSeq k) - Real.log (znTorusZ (LSeq k) N (znDualBeta N β) 0) / V(LSeq k) → 3 * Real.log (N / (2π β))`,
   vanishing identically at the self-dual coupling `β = znSelfDualBeta N = N / (2π)`.
-/

namespace SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality

open scoped Real BigOperators
open Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb

noncomputable section

/-! ### 1. Twisted-Sector Invariance & Exact Finite-Torus Fourier Expansion -/

section TorusTwistedSectors

/-- **Twisted-Sector Coboundary Invariance:** shifting the 2-cochain twist `t` by an exact
coboundary `d₁ η` leaves `znTorusZ L N β t` unchanged, so `znTorusZ` depends only on the
2-cohomology class `[t]` on `T⁴(L)`. -/
theorem znTorusZ_twist_coboundary_inv (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (N : ℕ) [NeZero N]
    (β : ℝ) (t : SCochain (ZMod N) L 2) (η : SCochain (ZMod N) L 1) :
    znTorusZ L N β (t + sd (ZMod N) L 1 η) = znTorusZ L N β t := by
  unfold znTorusZ; congr 1
  refine Fintype.sum_equiv (Equiv.addRight η) _ _ fun A => ?_
  refine Finset.prod_congr rfl fun p _ => congrArg (znVillainWeight N β) ?_
  have hAdd := congrFun (map_add (sd (ZMod N) L 1) A η) p
  rw [Pi.add_apply] at hAdd
  change (sd (ZMod N) L 1) A p + (t p + (sd (ZMod N) L 1) η p) = (sd (ZMod N) L 1) (A + η) p + t p
  rw [hAdd]; ring

private lemma znChar_sum_one {α : Type*} (N : ℕ) [NeZero N] (s : Finset α) (f : α → ZMod N) :
    znChar N 1 (∑ x ∈ s, f x) = ∏ x ∈ s, znChar N 1 (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [znChar]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, znChar_add_right, ih]

/-- **Exact Finite-Torus Fourier Expansion (`∀ L, ∀ N ≥ 1, ∀ β > 0`):**
for any twist `t : SCochain (ZMod N) L 2`,
`Z_{T⁴}(L, N, β, t) = √(1 / (2π β))^{|C²(T⁴)|} * ∑_{r : d₁* r = 0} (∏_p W_N(β*_N, r p)) * Re(χ_N(1, ⟨r, t⟩))`. -/
theorem znTorusZ_fourier_expansion (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (N : ℕ) [NeZero N]
    {β : ℝ} (hβ : 0 < β) (t : SCochain (ZMod N) L 2) :
    znTorusZ L N β t =
      (Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (Cell L 2) *
        ∑ r ∈ (Finset.univ : Finset (SCochain (ZMod N) L 2)).filter (fun r => sdAdj (ZMod N) L 1 r = 0),
          (∏ p : Cell L 2, znVillainWeight N (znDualBeta N β) (r p)) *
            (znChar N 1 (cochainDot (ZMod N) r t)).re := by
  have hNneC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let cS : ℝ := Real.sqrt (1 / (2 * Real.pi * β))
  have hCharMul : ∀ a b : ZMod N, znChar N a b = znChar N 1 (a * b) := fun a b => by
    rw [← znChar_mul_left, one_mul]
  have hC : ((znTorusZ L N β t : ℝ) : ℂ) =
      ((cS ^ Fintype.card (Cell L 2) : ℝ) : ℂ) *
        ∑ r ∈ (Finset.univ : Finset (SCochain (ZMod N) L 2)).filter (fun r => sdAdj (ZMod N) L 1 r = 0),
          ((∏ p : Cell L 2, znVillainWeight N (znDualBeta N β) (r p) : ℝ) : ℂ) *
            znChar N 1 (cochainDot (ZMod N) r t) := by
    unfold znTorusZ
    push_cast
    have hProdExp : ∀ A : SCochain (ZMod N) L 1,
        (∏ p : Cell L 2, (znVillainWeight N β (sd (ZMod N) L 1 A p + t p) : ℂ)) =
          (cS : ℂ) ^ Fintype.card (Cell L 2) *
            ∑ r : SCochain (ZMod N) L 2,
              (∏ p : Cell L 2, (znVillainWeight N (znDualBeta N β) (r p) : ℂ)) *
                znChar N 1 (cochainDot (ZMod N) (sd (ZMod N) L 1 A) r) * znChar N 1 (cochainDot (ZMod N) r t) := fun A => by
      simp_rw [znVillainWeight_fourier_self_duality (N := N) hβ]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.prod_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.prod_mul_distrib, mul_assoc]; congr 1
      unfold cochainDot
      rw [← znChar_add_right, ← Finset.sum_add_distrib, znChar_sum_one]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [hCharMul]; congr 1; ring
    simp_rw [hProdExp, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hInner : ∀ r : SCochain (ZMod N) L 2,
        (∑ A : SCochain (ZMod N) L 1,
          (∏ p : Cell L 2, (znVillainWeight N (znDualBeta N β) (r p) : ℂ)) *
            znChar N 1 (cochainDot (ZMod N) (sd (ZMod N) L 1 A) r) * znChar N 1 (cochainDot (ZMod N) r t)) =
          (∏ p : Cell L 2, (znVillainWeight N (znDualBeta N β) (r p) : ℂ)) * znChar N 1 (cochainDot (ZMod N) r t) *
            (if sdAdj (ZMod N) L 1 r = 0 then (N : ℂ) ^ Fintype.card (Cell L 1) else 0) := fun r => by
      have hRw : ∀ A : SCochain (ZMod N) L 1,
          (∏ p : Cell L 2, (znVillainWeight N (znDualBeta N β) (r p) : ℂ)) *
            znChar N 1 (cochainDot (ZMod N) (sd (ZMod N) L 1 A) r) * znChar N 1 (cochainDot (ZMod N) r t) =
          ((∏ p : Cell L 2, (znVillainWeight N (znDualBeta N β) (r p) : ℂ)) * znChar N 1 (cochainDot (ZMod N) r t)) *
            ∏ e : Cell L 1, znChar N (sdAdj (ZMod N) L 1 r e) (A e) := fun A => by
        rw [cochainDot_sd_eq_sdAdj (ZMod N) A r]; unfold cochainDot
        rw [znChar_sum_one]
        have hP : (∏ e : Cell L 1, znChar N 1 (A e * sdAdj (ZMod N) L 1 r e)) =
            ∏ e : Cell L 1, znChar N (sdAdj (ZMod N) L 1 r e) (A e) :=
          Finset.prod_congr rfl fun e _ => by rw [hCharMul ((sdAdj (ZMod N) L 1) r e) (A e)]; congr 1; ring
        rw [hP]; ring
      simp_rw [hRw, ← Finset.mul_sum]; congr 1
      rw [← Fintype.prod_sum]
      by_cases h0 : sdAdj (ZMod N) L 1 r = 0
      · rw [if_pos h0]
        calc ∏ e : Cell L 1, ∑ a : ZMod N, znChar N (sdAdj (ZMod N) L 1 r e) a
            = ∏ _e : Cell L 1, (N : ℂ) := Finset.prod_congr rfl fun e _ => by
                rw [h0, Pi.zero_apply, sum_znChar, if_pos rfl]
          _ = (N : ℂ) ^ Fintype.card (Cell L 1) := by rw [Finset.prod_const, Finset.card_univ]
      · rw [if_neg h0]
        obtain ⟨e₀, he₀⟩ : ∃ e₀ : Cell L 1, sdAdj (ZMod N) L 1 r e₀ ≠ 0 := by
          by_contra hAll; push Not at hAll; exact h0 (funext hAll)
        refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
        rw [sum_znChar N (sdAdj (ZMod N) L 1 r e₀), if_neg he₀]
    simp_rw [hInner]
    rw [← mul_assoc, mul_comm ((N : ℂ)⁻¹ ^ Fintype.card (Cell L 1)), mul_assoc]
    congr 1
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : sdAdj (ZMod N) L 1 r = 0
    · rw [if_pos hr, if_pos hr]
      have hCancel : (N : ℂ)⁻¹ ^ Fintype.card (Cell L 1) * (N : ℂ) ^ Fintype.card (Cell L 1) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hNneC, one_pow]
      calc (N : ℂ)⁻¹ ^ Fintype.card (Cell L 1) *
            ((∏ p : Cell L 2, (znVillainWeight N (znDualBeta N β) (r p) : ℂ)) * znChar N 1 (cochainDot (ZMod N) r t) *
              (N : ℂ) ^ Fintype.card (Cell L 1))
          = ((N : ℂ)⁻¹ ^ Fintype.card (Cell L 1) * (N : ℂ) ^ Fintype.card (Cell L 1)) *
            ((∏ p : Cell L 2, (znVillainWeight N (znDualBeta N β) (r p) : ℂ)) * znChar N 1 (cochainDot (ZMod N) r t)) := by ring
        _ = (∏ p : Cell L 2, (znVillainWeight N (znDualBeta N β) (r p) : ℂ)) * znChar N 1 (cochainDot (ZMod N) r t) := by
            rw [hCancel, one_mul]
    · simp [hr]
  have hRe := congrArg Complex.re hC
  rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum] at hRe
  rw [hRe]; congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end TorusTwistedSectors

/-! ### 2. Exact Periodic-Torus vs. Box Boundary Sandwich & Convergence -/

section TorusFreeEnergy

/-- Minimum value of the positive single-plaquette `ℤ_N` Villain weight over `ZMod N`. -/
def znVillainWeightMin (N : ℕ) [NeZero N] (β : ℝ) : ℝ :=
  (Finset.univ : Finset (ZMod N)).inf' Finset.univ_nonempty (znVillainWeight N β)

lemma znVillainWeightMin_pos (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) :
    0 < znVillainWeightMin N β := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (znVillainWeight N β)
  rw [znVillainWeightMin, ha]
  exact znVillainWeight_pos hβ a

lemma znVillainWeightMin_le (N : ℕ) [NeZero N] (β : ℝ) (a : ZMod N) :
    znVillainWeightMin N β ≤ znVillainWeight N β a :=
  Finset.inf'_le (znVillainWeight N β) (Finset.mem_univ a)

/-- Canonical inclusion of box cells `BoxCell L k` into periodic 4-torus cells `Cell L k`. -/
def boxToTorusCell {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {k : ℕ} (c : BoxCell L k) : Cell L k :=
  (c.1.1, fun μ => ((c.1.2 μ).val : ZMod (L μ)))

lemma boxToTorusCell_injective {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {k : ℕ} :
    Function.Injective (boxToTorusCell (L := L) (k := k)) := fun c₁ c₂ h => by
  have hDir : c₁.1.1.1 = c₂.1.1.1 := congrArg (fun x : Cell L k => x.1.1) h
  refine boxCell_ext hDir fun μ => ?_
  have hμ := congrFun (congrArg Prod.snd h) μ
  dsimp only [boxToTorusCell] at hμ
  have h1 := congrArg ZMod.val hμ
  rw [ZMod.val_natCast_of_lt (c₁.1.2 μ).isLt, ZMod.val_natCast_of_lt (c₂.1.2 μ).isLt] at h1
  exact h1

lemma sd_boxToTorusCell_eq_bd (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (N : ℕ) [NeZero N]
    (A : SCochain (ZMod N) L 1) (p : BoxCell L 2) :
    sd (ZMod N) L 1 A (boxToTorusCell p) =
      bd (ZMod N) L 1 (fun e => A (boxToTorusCell e)) p := by
  simp only [sd, bd, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : μ ∈ p.1.1.1
  · have hμ' : μ ∈ (boxToTorusCell p).1.1 := hμ
    rw [dif_pos hμ', dif_pos hμ]; congr 1; congr 1
    · congr 1; refine Prod.ext rfl (funext fun ρ => ?_)
      dsimp only [boxToTorusCell, boxFacePlus, boxStep, stepVec]
      by_cases hρ : ρ = μ
      · subst hρ; simp [Pi.add_apply]
      · simp [Pi.add_apply, hρ]
  · have hμ' : μ ∉ (boxToTorusCell p).1.1 := hμ
    rw [dif_neg hμ', dif_neg hμ]

private lemma card_cell_eq_choose_mul_vol (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (k : ℕ) :
    Fintype.card (Cell L k) = Nat.choose 4 k * ∏ μ : Fin 4, L μ := by
  unfold Cell Vertex
  rw [Fintype.card_prod, Fintype.card_pi]
  have hDir : Fintype.card (Dir k) = Nat.choose 4 k := by
    let e : Dir k ≃ ((Finset.univ : Finset (Fin 4)).powersetCard k) :=
      Equiv.subtypeEquivRight fun I =>
        ⟨fun h => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, h⟩,
         fun h => (Finset.mem_powersetCard.mp h).2⟩
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]
  simp only [hDir, ZMod.card]

private lemma sum_pi_restrict_emb {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (N : ℕ) [NeZero N] (f : α → β) (hf : Function.Injective f) (F : (α → ZMod N) → ℝ) :
    (∑ A : β → ZMod N, F (fun a => A (f a))) =
      (N : ℝ) ^ (Fintype.card β - Fintype.card α) * ∑ B : α → ZMod N, F B := by
  let P : β → Prop := fun b => b ∈ Finset.univ.image f
  have hSplit : (∑ A : β → ZMod N, F (fun a => A (f a))) =
      ∑ A1 : { b : β // P b } → ZMod N, ∑ A2 : { b : β // ¬ P b } → ZMod N,
        F (fun a => if h : P (f a) then A1 ⟨f a, h⟩ else A2 ⟨f a, h⟩) := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd P (fun _ : β => ZMod N)) _ _ fun A =>
      congrArg F (funext fun a => by by_cases h : P (f a) <;> simp [h])
  let e : α ≃ { b : β // P b } :=
    { toFun := fun a => ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
      invFun := fun b => Classical.choose (Finset.mem_image.mp b.2)
      left_inv := fun a => hf (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))).2
      right_inv := fun b => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp b.2)).2 }
  have hCardP : Fintype.card { b : β // P b } = Fintype.card α := (Fintype.card_congr e).symm
  have hCardNotP : Fintype.card { b : β // ¬ P b } = Fintype.card β - Fintype.card α := by
    have h := Fintype.card_subtype_compl P; omega
  rw [hSplit]
  have hIndep : ∀ (A1 : { b : β // P b } → ZMod N) (A2 : { b : β // ¬ P b } → ZMod N),
      F (fun a => (if h : P (f a) then A1 ⟨f a, h⟩ else A2 ⟨f a, h⟩)) = F (fun a => A1 (e a)) :=
    fun A1 A2 => congrArg F (funext fun a => dif_pos (e a).2)
  simp_rw [hIndep, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, hCardNotP,
    nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ => ZMod N) e.symm) _ _ fun A1 =>
    congrArg F (funext fun a => by simp [Equiv.piCongrLeft'])

private lemma sum_pi_restrict_zero_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (N : ℕ) [NeZero N] (f : α → β) (hf : Function.Injective f) (G : (β → ZMod N) → ℝ)
    (hG : ∀ A, 0 ≤ G A) :
    (∑ B : α → ZMod N, G (fun b => if h : b ∈ Finset.univ.image f then B (Classical.choose (Finset.mem_image.mp h)) else 0)) ≤
      ∑ A : β → ZMod N, G A := by
  let extB : (α → ZMod N) → (β → ZMod N) := fun B b =>
    if h : b ∈ Finset.univ.image f then B (Classical.choose (Finset.mem_image.mp h)) else 0
  have hInj : Function.Injective extB := fun B₁ B₂ hEq => funext fun a => by
    have h := congrFun hEq (f a)
    have hmem : f a ∈ Finset.univ.image f := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    simp only [extB, dif_pos hmem] at h
    have ha : Classical.choose (Finset.mem_image.mp hmem) = a :=
      hf (Classical.choose_spec (Finset.mem_image.mp hmem)).2
    rwa [ha] at h
  calc ∑ B : α → ZMod N, G (extB B)
      = ∑ A ∈ Finset.univ.image extB, G A := (Finset.sum_image fun _ _ _ _ h => hInj h).symm
    _ ≤ ∑ A : β → ZMod N, G A := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hG _

/-- **Exact Periodic-Torus vs. Free/Cold Box Boundary Sandwich (`∀ L', ∀ N ≥ 1, ∀ β > 0`):**
On `L = boxDualL L'` (`L μ = L' μ + 1 ≥ 2`), `znTorusZ L N β 0` is sandwiched between
`znColdDualZ L' N β` and `znFreeZ L N β` with explicit boundary-surface factors. -/
theorem znTorusZ_box_sandwich (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (N : ℕ) [NeZero N]
    {β : ℝ} (hβ : 0 < β) :
    let L := boxDualL L'
    haveI : ∀ μ, NeZero (L μ) := fun _ => ⟨Nat.succ_ne_zero _⟩
    ((N : ℝ)⁻¹) ^ (Fintype.card (Cell L 1) - Fintype.card (BoxCell L' 3)) *
        (znVillainWeightMin N β) ^ (Fintype.card (Cell L 2) - Fintype.card (BoxCell L' 2)) *
        znColdDualZ L' N β ≤ znTorusZ L N β 0 ∧
    znTorusZ L N β 0 ≤
      (znVillainWeight N β 0) ^ (Fintype.card (Cell L 2) - Fintype.card (BoxCell L 2)) *
        znFreeZ L N β := by
  intro L
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hW0pos : 0 < znVillainWeight N β 0 := znVillainWeight_pos hβ 0
  have hWminPos : 0 < znVillainWeightMin N β := znVillainWeightMin_pos N hβ
  have hLe1 : Fintype.card (BoxCell L 1) ≤ Fintype.card (Cell L 1) :=
    Fintype.card_le_of_injective (boxToTorusCell (L := L) (k := 1)) boxToTorusCell_injective
  have hLe2 : Fintype.card (BoxCell L 2) ≤ Fintype.card (Cell L 2) :=
    Fintype.card_le_of_injective (boxToTorusCell (L := L) (k := 2)) boxToTorusCell_injective
  let embCold1 : ColdIntCell L' 1 → Cell L 1 := fun e => boxToTorusCell e.1
  let embCold2 : BoxCell L' 2 → Cell L 2 := fun p => boxToTorusCell (boxHodgeCell L' (k := 2) (by omega) p).1
  have hInjC1 : Function.Injective embCold1 := boxToTorusCell_injective.comp Subtype.val_injective
  have hInjC2 : Function.Injective embCold2 :=
    boxToTorusCell_injective.comp (Subtype.val_injective.comp (boxHodgeCell L' (k := 2) (by omega)).injective)
  have hLeC1 : Fintype.card (BoxCell L' 3) ≤ Fintype.card (Cell L 1) := by
    have hEq := Fintype.card_congr (boxHodgeCell L' (k := 3) (by omega))
    rw [hEq]; exact Fintype.card_le_of_injective embCold1 hInjC1
  have hLeC2 : Fintype.card (BoxCell L' 2) ≤ Fintype.card (Cell L 2) :=
    Fintype.card_le_of_injective embCold2 hInjC2
  refine ⟨?_, ?_⟩
  · -- Lower bound: restrict `znTorusZ` to `ColdIntCell L' 1`
    let extA : (ColdIntCell L' 1 → ZMod N) → SCochain (ZMod N) L 1 := fun B e =>
      if h : e ∈ Finset.univ.image embCold1 then B (Classical.choose (Finset.mem_image.mp h)) else 0
    have hRestr : ∀ (B : ColdIntCell L' 1 → ZMod N) (e : BoxCell L 1),
        extA B (boxToTorusCell e) = extendColdZero (ZMod N) L' B e := fun B e => by
      dsimp only [extA, extendColdZero]
      by_cases hInt : IsColdIntCell L' e
      · have hmem : boxToTorusCell e ∈ Finset.univ.image embCold1 :=
          Finset.mem_image.mpr ⟨⟨e, hInt⟩, Finset.mem_univ _, rfl⟩
        rw [dif_pos hmem, dif_pos hInt]
        have hEq : Classical.choose (Finset.mem_image.mp hmem) = ⟨e, hInt⟩ :=
          hInjC1 (Classical.choose_spec (Finset.mem_image.mp hmem)).2
        rw [hEq]
      · have hnot : boxToTorusCell e ∉ Finset.univ.image embCold1 := by
          intro hmem; rcases Finset.mem_image.mp hmem with ⟨⟨e', he'⟩, _, hEq⟩
          have : e' = e := boxToTorusCell_injective hEq
          exact hInt (this ▸ he')
        rw [dif_neg hnot, dif_neg hInt]
    have hTermGe : ∀ B : ColdIntCell L' 1 → ZMod N,
        (znVillainWeightMin N β) ^ (Fintype.card (Cell L 2) - Fintype.card (BoxCell L' 2)) *
          (∏ p : BoxCell L' 2, znVillainWeight N β (bd (ZMod N) L 1 (extendColdZero (ZMod N) L' B) (boxHodgeCell L' (k := 2) (by omega) p).1)) ≤
        ∏ p : Cell L 2, znVillainWeight N β (sd (ZMod N) L 1 (extA B) p + 0) := fun B => by
      let S2 : Finset (Cell L 2) := Finset.univ.image embCold2
      have hCardS2 : S2.card = Fintype.card (BoxCell L' 2) := by
        rw [Finset.card_image_of_injective _ hInjC2, Finset.card_univ]
      have hCardComp : (Finset.univ \ S2).card = Fintype.card (Cell L 2) - Fintype.card (BoxCell L' 2) := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hCardS2]
      rw [← Finset.prod_sdiff (Finset.subset_univ S2)]
      have hS2eq : (∏ p ∈ S2, znVillainWeight N β (sd (ZMod N) L 1 (extA B) p + 0)) =
          ∏ p : BoxCell L' 2, znVillainWeight N β (bd (ZMod N) L 1 (extendColdZero (ZMod N) L' B) (boxHodgeCell L' (k := 2) (by omega) p).1) := by
        rw [Finset.prod_image (fun _ _ _ _ h => hInjC2 h)]
        refine Finset.prod_congr rfl fun p _ => by
          rw [add_zero]; dsimp only [embCold2]
          rw [sd_boxToTorusCell_eq_bd L N (extA B) (boxHodgeCell L' (k := 2) (by omega) p).1]
          have hExt : (fun e : BoxCell L 1 => extA B (boxToTorusCell e)) = extendColdZero (ZMod N) L' B :=
            funext fun e => hRestr B e
          rw [hExt]
      have hCompGe : (znVillainWeightMin N β) ^ (Fintype.card (Cell L 2) - Fintype.card (BoxCell L' 2)) ≤
          ∏ p ∈ Finset.univ \ S2, znVillainWeight N β (sd (ZMod N) L 1 (extA B) p + 0) := by
        rw [← hCardComp, ← Finset.prod_const]
        exact Finset.prod_le_prod (fun _ _ => hWminPos.le) fun p _ => znVillainWeightMin_le N β _
      rw [hS2eq]
      exact mul_le_mul_of_nonneg_right hCompGe (Finset.prod_nonneg fun _ _ => (znVillainWeight_pos hβ _).le)
    have hSumGe := (Finset.sum_le_sum fun B _ => hTermGe B).trans
      (sum_pi_restrict_zero_le N embCold1 hInjC1
        (fun A => ∏ p : Cell L 2, znVillainWeight N β (sd (ZMod N) L 1 A p + 0))
        (fun _ => Finset.prod_nonneg fun _ _ => (znVillainWeight_pos hβ _).le))
    rw [← Finset.mul_sum] at hSumGe
    have hCardCold1 : Fintype.card (ColdIntCell L' 1) = Fintype.card (BoxCell L' 3) :=
      (Fintype.card_congr (boxHodgeCell L' (k := 3) (by omega))).symm
    have hProdEqCold : ∀ B : ColdIntCell L' 1 → ZMod N,
        znColdDualWeight L' N β B =
          ∏ p : BoxCell L' 2, znVillainWeight N β (bd (ZMod N) L 1 (extendColdZero (ZMod N) L' B) (boxHodgeCell L' (k := 2) (by omega) p).1) :=
      fun B => (Fintype.prod_equiv (boxHodgeCell L' (k := 2) (by omega)) _ _ fun _ => rfl).symm
    have hPowSplit : ((N : ℝ)⁻¹) ^ (Fintype.card (Cell L 1) - Fintype.card (BoxCell L' 3)) *
        ((N : ℝ)⁻¹) ^ Fintype.card (BoxCell L' 3) = ((N : ℝ)⁻¹) ^ Fintype.card (Cell L 1) := by
      rw [← pow_add, Nat.sub_add_cancel hLeC1]
    unfold znTorusZ znColdDualZ
    rw [hCardCold1]; simp_rw [hProdEqCold]
    calc ((N : ℝ)⁻¹) ^ (Fintype.card (Cell L 1) - Fintype.card (BoxCell L' 3)) *
          (znVillainWeightMin N β) ^ (Fintype.card (Cell L 2) - Fintype.card (BoxCell L' 2)) *
          (((N : ℝ)⁻¹) ^ Fintype.card (BoxCell L' 3) *
            ∑ B : ColdIntCell L' 1 → ZMod N,
              ∏ p : BoxCell L' 2, znVillainWeight N β (bd (ZMod N) L 1 (extendColdZero (ZMod N) L' B) (boxHodgeCell L' (k := 2) (by omega) p).1))
        = ((N : ℝ)⁻¹) ^ Fintype.card (Cell L 1) *
            ((znVillainWeightMin N β) ^ (Fintype.card (Cell L 2) - Fintype.card (BoxCell L' 2)) *
              ∑ B : ColdIntCell L' 1 → ZMod N,
                ∏ p : BoxCell L' 2, znVillainWeight N β (bd (ZMod N) L 1 (extendColdZero (ZMod N) L' B) (boxHodgeCell L' (k := 2) (by omega) p).1)) := by
          rw [← hPowSplit]; ring
      _ ≤ ((N : ℝ)⁻¹) ^ Fintype.card (Cell L 1) *
            ∑ A : SCochain (ZMod N) L 1, ∏ p : Cell L 2, znVillainWeight N β (sd (ZMod N) L 1 A p + 0) :=
          mul_le_mul_of_nonneg_left hSumGe (by positivity)
  · -- Upper bound: drop wrap-around plaquettes (`≤ W_N(β, 0)`) and average over wrap-around links
    let S2 : Finset (Cell L 2) := Finset.univ.image (boxToTorusCell (L := L) (k := 2))
    have hCardS2 : S2.card = Fintype.card (BoxCell L 2) := by
      rw [Finset.card_image_of_injective _ boxToTorusCell_injective, Finset.card_univ]
    have hCardComp : (Finset.univ \ S2).card = Fintype.card (Cell L 2) - Fintype.card (BoxCell L 2) := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hCardS2]
    have hTermLe : ∀ A : SCochain (ZMod N) L 1,
        (∏ p : Cell L 2, znVillainWeight N β (sd (ZMod N) L 1 A p + 0)) ≤
          (znVillainWeight N β 0) ^ (Fintype.card (Cell L 2) - Fintype.card (BoxCell L 2)) *
            znFreeWeight L N β (fun e => A (boxToTorusCell e)) := fun A => by
      rw [← Finset.prod_sdiff (Finset.subset_univ S2)]
      have hS2eq : (∏ p ∈ S2, znVillainWeight N β (sd (ZMod N) L 1 A p + 0)) =
          znFreeWeight L N β (fun e => A (boxToTorusCell e)) := by
        rw [Finset.prod_image (fun _ _ _ _ h => boxToTorusCell_injective h)]
        unfold znFreeWeight
        exact Finset.prod_congr rfl fun p _ => by
          rw [add_zero, sd_boxToTorusCell_eq_bd L N A p]
      have hCompLe : (∏ p ∈ Finset.univ \ S2, znVillainWeight N β (sd (ZMod N) L 1 A p + 0)) ≤
          (znVillainWeight N β 0) ^ (Fintype.card (Cell L 2) - Fintype.card (BoxCell L 2)) := by
        rw [← hCardComp, ← Finset.prod_const]
        exact Finset.prod_le_prod (fun _ _ => (znVillainWeight_pos hβ _).le) fun p _ => znVillainWeight_le_zero hβ _
      rw [hS2eq]
      exact mul_le_mul_of_nonneg_right hCompLe (znFreeWeight_pos L N hβ _).le
    have hSumLe : (∑ A : SCochain (ZMod N) L 1, ∏ p : Cell L 2, znVillainWeight N β (sd (ZMod N) L 1 A p + 0)) ≤
        (znVillainWeight N β 0) ^ (Fintype.card (Cell L 2) - Fintype.card (BoxCell L 2)) *
          ((N : ℝ) ^ (Fintype.card (Cell L 1) - Fintype.card (BoxCell L 1)) *
            ∑ B : ZNBoxConfig L N, znFreeWeight L N β B) := by
      calc _ ≤ ∑ A : SCochain (ZMod N) L 1,
              (znVillainWeight N β 0) ^ (Fintype.card (Cell L 2) - Fintype.card (BoxCell L 2)) *
                znFreeWeight L N β (fun e => A (boxToTorusCell e)) := Finset.sum_le_sum fun A _ => hTermLe A
        _ = (znVillainWeight N β 0) ^ (Fintype.card (Cell L 2) - Fintype.card (BoxCell L 2)) *
              ∑ A : SCochain (ZMod N) L 1, znFreeWeight L N β (fun e => A (boxToTorusCell e)) := by rw [← Finset.mul_sum]
        _ = _ := by
            congr 1
            exact sum_pi_restrict_emb N (boxToTorusCell (L := L) (k := 1)) boxToTorusCell_injective (znFreeWeight L N β)
    have hPowCancel : ((N : ℝ)⁻¹) ^ Fintype.card (Cell L 1) *
        (N : ℝ) ^ (Fintype.card (Cell L 1) - Fintype.card (BoxCell L 1)) =
        ((N : ℝ)⁻¹) ^ Fintype.card (BoxCell L 1) := by
      have hSub : (Fintype.card (Cell L 1) - Fintype.card (BoxCell L 1)) + Fintype.card (BoxCell L 1) =
          Fintype.card (Cell L 1) := Nat.sub_add_cancel hLe1
      nth_rw 1 [← hSub]
      rw [pow_add, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hNpos.ne', one_pow, one_mul]
    unfold znTorusZ znFreeZ
    calc ((N : ℝ)⁻¹) ^ Fintype.card (Cell L 1) *
          ∑ A : SCochain (ZMod N) L 1, ∏ p : Cell L 2, znVillainWeight N β (sd (ZMod N) L 1 A p + 0)
        ≤ ((N : ℝ)⁻¹) ^ Fintype.card (Cell L 1) *
            ((znVillainWeight N β 0) ^ (Fintype.card (Cell L 2) - Fintype.card (BoxCell L 2)) *
              ((N : ℝ) ^ (Fintype.card (Cell L 1) - Fintype.card (BoxCell L 1)) *
                ∑ B : ZNBoxConfig L N, znFreeWeight L N β B)) :=
          mul_le_mul_of_nonneg_left hSumLe (by positivity)
      _ = (znVillainWeight N β 0) ^ (Fintype.card (Cell L 2) - Fintype.card (BoxCell L 2)) *
            (((N : ℝ)⁻¹) ^ Fintype.card (BoxCell L 1) * ∑ B : ZNBoxConfig L N, znFreeWeight L N β B) := by
          rw [← hPowCancel]; ring

private lemma znTorusZ_congr_L {L₁ L₂ : Fin 4 → ℕ} [∀ μ, NeZero (L₁ μ)] [∀ μ, NeZero (L₂ μ)]
    (h : L₁ = L₂) (N : ℕ) [NeZero N] (β : ℝ) :
    znTorusZ L₁ N β 0 = znTorusZ L₂ N β 0 := by
  subst h; congr 1

/-- **Periodic 4-Torus Free-Energy Convergence (`∀ N ≥ 1`, `∀ β > 0`):**
Along any growing 4-torus sequence `LSeq k μ → ∞` (`LSeq k μ ≥ 2`), the untwisted periodic-torus
per-site free energy `Real.log (znTorusZ (LSeq k) N β 0) / V(LSeq k)` converges to `znFreeEnergy N β`. -/
theorem tendsto_znTorusZ_freeEnergy (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (LSeq : ℕ → (Fin 4 → ℕ)) [∀ k μ, NeZero (LSeq k μ)]
    (hGrow : ∀ μ : Fin 4, Tendsto (fun k => LSeq k μ) atTop atTop) :
    Tendsto (fun k => Real.log (znTorusZ (LSeq k) N β 0) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))
      atTop (nhds (znFreeEnergy N β)) := by
  let L' : ℕ → (Fin 4 → ℕ) := fun k μ => max 1 (LSeq k μ - 1)
  have _ : ∀ k μ, NeZero (L' k μ) := fun _ _ => ⟨by dsimp only [L']; omega⟩
  have hGrow' : ∀ μ : Fin 4, Tendsto (fun k => L' k μ) atTop atTop := fun μ =>
    tendsto_atTop_mono (fun k => le_max_right 1 (LSeq k μ - 1)) ((tendsto_sub_atTop_nat 1).comp (hGrow μ))
  have hEvGe2 : ∀ᶠ k in atTop, ∀ μ : Fin 4, 2 ≤ LSeq k μ := by
    filter_upwards [(hGrow 0).eventually_ge_atTop 2, (hGrow 1).eventually_ge_atTop 2,
      (hGrow 2).eventually_ge_atTop 2, (hGrow 3).eventually_ge_atTop 2] with k c0 c1 c2 c3 μ
    fin_cases μ <;> assumption
  have hEvEq : ∀ᶠ k in atTop, boxDualL (L' k) = LSeq k := by
    filter_upwards [hEvGe2] with k hk
    funext μ; have := hk μ; dsimp only [boxDualL, L']; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hW0pos : 0 < znVillainWeight N β 0 := znVillainWeight_pos hβ 0
  have hWminPos : 0 < znVillainWeightMin N β := znVillainWeightMin_pos N hβ
  have hVolRatio : Tendsto (fun k => (∏ μ : Fin 4, (L' k μ : ℝ)) / (∏ μ : Fin 4, (boxDualL (L' k) μ : ℝ)))
      atTop (nhds 1) := by
    have hInv : Tendsto (fun k => (1 : ℝ) / ((∏ μ : Fin 4, ((L' k μ + 1 : ℕ) : ℝ)) / (∏ μ : Fin 4, (L' k μ : ℝ))))
        atTop (nhds ((1 : ℝ) / 1)) :=
      tendsto_const_nhds.div (tendsto_vol_ratio_succ L' hGrow') one_ne_zero
    rw [div_one] at hInv
    refine hInv.congr fun k => ?_
    simp only [one_div, inv_div, boxDualL]
  have h41 : (Nat.choose 4 1 : ℝ) = 4 := by norm_num [Nat.choose]
  have h42 : (Nat.choose 4 2 : ℝ) = 6 := by norm_num [Nat.choose]
  have h43 : (Nat.choose 4 3 : ℝ) = 4 := by norm_num [Nat.choose]
  have hLimLo : Tendsto (fun k =>
      ((4 : ℝ) - ((Fintype.card (BoxCell (L' k) 3) : ℝ) / (∏ μ : Fin 4, (L' k μ : ℝ))) *
          ((∏ μ : Fin 4, (L' k μ : ℝ)) / (∏ μ : Fin 4, (boxDualL (L' k) μ : ℝ)))) *
        Real.log ((N : ℝ)⁻¹) +
      ((6 : ℝ) - ((Fintype.card (BoxCell (L' k) 2) : ℝ) / (∏ μ : Fin 4, (L' k μ : ℝ))) *
          ((∏ μ : Fin 4, (L' k μ : ℝ)) / (∏ μ : Fin 4, (boxDualL (L' k) μ : ℝ)))) *
        Real.log (znVillainWeightMin N β) +
      (Real.log (znColdDualZ (L' k) N β) / (∏ μ : Fin 4, (L' k μ : ℝ))) *
        ((∏ μ : Fin 4, (L' k μ : ℝ)) / (∏ μ : Fin 4, (boxDualL (L' k) μ : ℝ))))
      atTop (nhds (znFreeEnergy N β)) := by
    have h1 : Tendsto (fun k =>
        (4 : ℝ) - ((Fintype.card (BoxCell (L' k) 3) : ℝ) / (∏ μ : Fin 4, (L' k μ : ℝ))) *
          ((∏ μ : Fin 4, (L' k μ : ℝ)) / (∏ μ : Fin 4, (boxDualL (L' k) μ : ℝ))))
        atTop (nhds 0) := by
      simpa [h43] using (tendsto_const_nhds (x := (4 : ℝ))).sub ((tendsto_card_boxCell_div_vol 3 L' hGrow').mul hVolRatio)
    have h2 : Tendsto (fun k =>
        (6 : ℝ) - ((Fintype.card (BoxCell (L' k) 2) : ℝ) / (∏ μ : Fin 4, (L' k μ : ℝ))) *
          ((∏ μ : Fin 4, (L' k μ : ℝ)) / (∏ μ : Fin 4, (boxDualL (L' k) μ : ℝ))))
        atTop (nhds 0) := by
      simpa [h42] using (tendsto_const_nhds (x := (6 : ℝ))).sub ((tendsto_card_boxCell_div_vol 2 L' hGrow').mul hVolRatio)
    have h3 : Tendsto (fun k =>
        (Real.log (znColdDualZ (L' k) N β) / (∏ μ : Fin 4, (L' k μ : ℝ))) *
          ((∏ μ : Fin 4, (L' k μ : ℝ)) / (∏ μ : Fin 4, (boxDualL (L' k) μ : ℝ))))
        atTop (nhds (znFreeEnergy N β)) := by
      simpa only [mul_one] using (tendsto_znColdDualZ_freeEnergy N hβ L' hGrow').mul hVolRatio
    simpa only [zero_mul, zero_add] using ((h1.mul_const _).add (h2.mul_const _)).add h3
  have hLimHi : Tendsto (fun k =>
      ((6 : ℝ) - (Fintype.card (BoxCell (LSeq k) 2) : ℝ) / (∏ μ : Fin 4, (LSeq k μ : ℝ))) *
        Real.log (znVillainWeight N β 0) +
      Real.log (znFreeZ (LSeq k) N β) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))
      atTop (nhds (znFreeEnergy N β)) := by
    have h1 : Tendsto (fun k =>
        (6 : ℝ) - (Fintype.card (BoxCell (LSeq k) 2) : ℝ) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))
        atTop (nhds 0) := by
      simpa [h42] using (tendsto_const_nhds (x := (6 : ℝ))).sub (tendsto_card_boxCell_div_vol 2 LSeq hGrow)
    simpa only [zero_mul, zero_add] using (h1.mul_const _).add (tendsto_znFreeZ_freeEnergy N hβ LSeq hGrow)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLimLo hLimHi ?_ ?_
  · filter_upwards [hEvEq] with k hk
    have hS := (znTorusZ_box_sandwich (L' k) N hβ).1
    have hVpos' : (0 : ℝ) < ∏ μ : Fin 4, (L' k μ : ℝ) :=
      Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    have hVpos : (0 : ℝ) < ∏ μ : Fin 4, (boxDualL (L' k) μ : ℝ) :=
      Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (Nat.succ_pos _)
    have _ : ∀ μ, NeZero (boxDualL (L' k) μ) := fun _ => ⟨Nat.succ_ne_zero _⟩
    have hLog := Real.log_le_log (mul_pos (mul_pos (pow_pos (inv_pos.mpr hNpos) _) (pow_pos hWminPos _))
      (znColdDualZ_pos (L' k) N hβ)) hS
    rw [Real.log_mul (mul_pos (pow_pos (inv_pos.mpr hNpos) _) (pow_pos hWminPos _)).ne'
        (znColdDualZ_pos (L' k) N hβ).ne',
      Real.log_mul (pow_pos (inv_pos.mpr hNpos) _).ne' (pow_pos hWminPos _).ne',
      Real.log_pow, Real.log_pow] at hLog
    have hLeC1 : Fintype.card (BoxCell (L' k) 3) ≤ Fintype.card (Cell (boxDualL (L' k)) 1) := by
      rw [Fintype.card_congr (boxHodgeCell (L' k) (k := 3) (by omega))]
      exact Fintype.card_le_of_injective (fun e : ColdIntCell (L' k) 1 => boxToTorusCell e.1)
        (boxToTorusCell_injective.comp Subtype.val_injective)
    have hLeC2 : Fintype.card (BoxCell (L' k) 2) ≤ Fintype.card (Cell (boxDualL (L' k)) 2) :=
      Fintype.card_le_of_injective (fun p : BoxCell (L' k) 2 => boxToTorusCell (boxHodgeCell (L' k) (k := 2) (by omega) p).1)
        (boxToTorusCell_injective.comp (Subtype.val_injective.comp (boxHodgeCell (L' k) (k := 2) (by omega)).injective))
    have hc1 : (Fintype.card (Cell (boxDualL (L' k)) 1) : ℝ) = 4 * ∏ μ : Fin 4, (boxDualL (L' k) μ : ℝ) := by
      rw [card_cell_eq_choose_mul_vol, Nat.cast_mul, h41, Nat.cast_prod]
    have hc2 : (Fintype.card (Cell (boxDualL (L' k)) 2) : ℝ) = 6 * ∏ μ : Fin 4, (boxDualL (L' k) μ : ℝ) := by
      rw [card_cell_eq_choose_mul_vol, Nat.cast_mul, h42, Nat.cast_prod]
    have hDiv := div_le_div_of_nonneg_right hLog hVpos.le
    have hEqL : Real.log (znTorusZ (boxDualL (L' k)) N β 0) / (∏ μ : Fin 4, (boxDualL (L' k) μ : ℝ)) =
        Real.log (znTorusZ (LSeq k) N β 0) / (∏ μ : Fin 4, (LSeq k μ : ℝ)) := by
      rw [znTorusZ_congr_L hk N β]; simp_rw [hk]
    rw [hEqL] at hDiv
    refine le_trans (le_of_eq ?_) hDiv
    rw [Nat.cast_sub hLeC1, Nat.cast_sub hLeC2, hc1, hc2]
    field_simp [hVpos.ne', hVpos'.ne']
  · filter_upwards [hEvEq] with k hk
    have _ : ∀ μ, NeZero (boxDualL (L' k) μ) := fun _ => ⟨Nat.succ_ne_zero _⟩
    have hS := (znTorusZ_box_sandwich (L' k) N hβ).2
    have hVpos : (0 : ℝ) < ∏ μ : Fin 4, (LSeq k μ : ℝ) :=
      Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    rw [znTorusZ_congr_L hk N β] at hS
    have hS' : znTorusZ (LSeq k) N β 0 ≤
        (znVillainWeight N β 0) ^ (Fintype.card (Cell (LSeq k) 2) - Fintype.card (BoxCell (LSeq k) 2)) *
          znFreeZ (LSeq k) N β := by
      simpa only [hk] using hS
    have hLog := Real.log_le_log (znTorusZ_pos (LSeq k) N hβ 0) hS'
    rw [Real.log_mul (pow_pos hW0pos _).ne' (znFreeZ_pos _ N hβ).ne', Real.log_pow] at hLog
    have hLe2 : Fintype.card (BoxCell (LSeq k) 2) ≤ Fintype.card (Cell (LSeq k) 2) :=
      Fintype.card_le_of_injective (boxToTorusCell (L := LSeq k) (k := 2)) boxToTorusCell_injective
    have hc2 : (Fintype.card (Cell (LSeq k) 2) : ℝ) = 6 * ∏ μ : Fin 4, (LSeq k μ : ℝ) := by
      rw [card_cell_eq_choose_mul_vol, Nat.cast_mul, h42, Nat.cast_prod]
    have hDiv := div_le_div_of_nonneg_right hLog hVpos.le
    refine hDiv.trans_eq ?_
    rw [Nat.cast_sub hLe2, hc2]
    field_simp [hVpos.ne']

/-- **Exact Periodic 4-Torus Free-Energy Self-Duality (`∀ N ≥ 1`, `∀ β > 0`):**
Along any growing 4-torus sequence `LSeq k μ → ∞`:
`(log Z_{T⁴}(LSeq k, N, β, 0) - log Z_{T⁴}(LSeq k, N, β*_N, 0)) / V(LSeq k) → 3 * log(N / (2π β))`,
vanishing identically at the self-dual coupling `β = znSelfDualBeta N = N / (2π)`. -/
theorem tendsto_znTorusZ_freeEnergy_self_duality (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (LSeq : ℕ → (Fin 4 → ℕ)) [∀ k μ, NeZero (LSeq k μ)]
    (hGrow : ∀ μ : Fin 4, Tendsto (fun k => LSeq k μ) atTop atTop) :
    Tendsto (fun k =>
      Real.log (znTorusZ (LSeq k) N β 0) / (∏ μ : Fin 4, (LSeq k μ : ℝ)) -
      Real.log (znTorusZ (LSeq k) N (znDualBeta N β) 0) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))
      atTop (nhds (3 * Real.log ((N : ℝ) / (2 * Real.pi * β)))) := by
  have hSub := (tendsto_znTorusZ_freeEnergy N hβ LSeq hGrow).sub
    (tendsto_znTorusZ_freeEnergy N (znDualBeta_pos (N := N) hβ) LSeq hGrow)
  rwa [(znFreeEnergy_self_duality N hβ).1] at hSub

end TorusFreeEnergy

end
end SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality
