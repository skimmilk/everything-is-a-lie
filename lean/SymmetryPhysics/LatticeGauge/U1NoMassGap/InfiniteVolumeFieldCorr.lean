/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1NoMassGap.RealMonopoleVarianceBound
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.U1BulkState

/-!
# Infinite-Volume Field-Strength Two-Point Function & Centered-Box Convergence (`∀ β > 0`)

Constructs the infinite-volume free-BC Villain field-strength two-point function
`u1BulkFieldCorr β p q` and its quadratic form `u1BulkFieldQuad β f` on `ℤ⁴` from the
absolutely convergent Fourier series of the bounded gauge-invariant Villain field-strength
observable `E_p`:

1. **Infinite-Volume Field-Strength Two-Point Function (`u1BulkFieldCorr`, `u1BulkFieldQuad`):**
   Defined via the absolutely summable double Fourier series over `ℤ × ℤ`; proves symmetry,
   full `ℤ⁴` translation invariance, positive semidefiniteness, Cauchy–Schwarz
   `|G_β(p, q)| ≤ √(G_β(p, p) G_β(q, q))`, and the triangle inequality for `√(u1BulkFieldQuad β f)`.
2. **Exact Finite-Box to Infinite-Volume Limit (`tendsto_boxFieldQuadExpect_centeredBox`):**
   For every finitely supported real 2-form `f : PlaqZ4 →₀ ℝ` and every `β > 0`, the finite-box
   Villain quadratic expectation on centered cubes `[-n, n]⁴` converges to `u1BulkFieldQuad β f`
   as `n → ∞`.
-/

open scoped Real BigOperators Topology
open MeasureTheory Filter

namespace SymmetryPhysics.LatticeGauge.U1NoMassGap

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-! ### 1. Infinite-Volume Field-Strength Correlation `u1BulkFieldCorr` & Basic Properties -/

section BulkFieldCorr

/-- Infinite-volume free-BC Villain field-strength two-point function `⟨E_p E_q⟩_{∞, β}` defined via
the absolutely convergent double Fourier series of `villainFieldStrengthU1 β`. -/
def u1BulkFieldCorr (β : ℝ) (p q : PlaqZ4) : ℝ :=
  (∑' mn : ℤ × ℤ,
    villainFieldFourierCoeff β mn.1 * villainFieldFourierCoeff β mn.2 *
      (u1BulkWilson β (mn.1 • plaqCurrentZ4 p + mn.2 • plaqCurrentZ4 q) : ℂ)).re

lemma summable_norm_fourierProd {β : ℝ} (hβ : 0 < β) :
    Summable (fun mn : ℤ × ℤ =>
      ‖villainFieldFourierCoeff β mn.1 * villainFieldFourierCoeff β mn.2‖) := by
  have h1 := summable_norm_villainFieldFourierCoeff hβ
  exact (h1.mul_of_nonneg h1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr fun mn => by
    rw [norm_mul]

lemma summable_u1BulkFieldCorr_terms {β : ℝ} (hβ : 0 < β) (p q : PlaqZ4) :
    Summable (fun mn : ℤ × ℤ =>
      villainFieldFourierCoeff β mn.1 * villainFieldFourierCoeff β mn.2 *
        (u1BulkWilson β (mn.1 • plaqCurrentZ4 p + mn.2 • plaqCurrentZ4 q) : ℂ)) :=
  (summable_norm_fourierProd hβ).of_norm_bounded fun mn => by
    have hB := u1BulkWilson_bounds (mn.1 • plaqCurrentZ4 p + mn.2 • plaqCurrentZ4 q) hβ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hB.1]
    exact mul_le_of_le_one_right (norm_nonneg _) hB.2

lemma u1BulkFieldCorr_symm {β : ℝ} (_hβ : 0 < β) (p q : PlaqZ4) :
    u1BulkFieldCorr β p q = u1BulkFieldCorr β q p := by
  unfold u1BulkFieldCorr; refine congrArg Complex.re ?_
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq]
  refine tsum_congr fun mn => by simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, add_comm]; ring

lemma translateCurrent_plaqCurrentZ4 (w : SiteZ4) (p : PlaqZ4) :
    translateCurrent w (plaqCurrentZ4 p) = plaqCurrentZ4 (p.1, transSiteZ4 w p.2) := by
  apply Subtype.ext; ext e
  simp only [translateCurrent, plaqCurrentZ4, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    transCurrentRaw_apply, plaqCurrentRaw, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
  have hStep : ∀ (x : SiteZ4) (μ : Fin 4), stepZ4 (transSiteZ4 w x) μ = transSiteZ4 w (stepZ4 x μ) := fun x μ => by
    funext ρ; by_cases hρ : ρ = μ <;> simp [stepZ4, transSiteZ4, hρ]; ring
  have hEq : ∀ (μ : Fin 4) (x : SiteZ4), ((μ, x) = (transLinkZ4Equiv w).symm e) ↔ ((μ, transSiteZ4 w x) = e) := fun μ x =>
    ⟨fun h => by simpa using congrArg (transLinkZ4Equiv w) h, fun h => by
      have h1 := congrArg (transLinkZ4Equiv w).symm h
      have hInv : (transLinkZ4Equiv w).symm (μ, transSiteZ4 w x) = (μ, x) :=
        Prod.ext rfl (funext fun ρ => by simp [transLinkZ4Equiv, transSiteZ4])
      rwa [hInv] at h1⟩
  simp only [hStep, hEq]

lemma u1BulkFieldCorr_translate {β : ℝ} (hβ : 0 < β) (w : SiteZ4) (p q : PlaqZ4) :
    u1BulkFieldCorr β (p.1, transSiteZ4 w p.2) (q.1, transSiteZ4 w q.2) = u1BulkFieldCorr β p q := by
  unfold u1BulkFieldCorr; refine congrArg Complex.re (tsum_congr fun mn => ?_)
  rw [← translateCurrent_plaqCurrentZ4, ← translateCurrent_plaqCurrentZ4,
    ← map_zsmul, ← map_zsmul, ← map_add, u1BulkWilson_translate w _ hβ]

/-- Infinite-volume Villain field-strength quadratic form `⟨(E, f)²⟩_{∞, β}` for any finitely
supported real 2-form `f : PlaqZ4 →₀ ℝ`. -/
def u1BulkFieldQuad (β : ℝ) (f : PlaqZ4 →₀ ℝ) : ℝ :=
  f.sum fun p a => f.sum fun q b => a * b * u1BulkFieldCorr β p q

lemma u1BulkFieldQuad_zero (β : ℝ) : u1BulkFieldQuad β 0 = 0 := by simp [u1BulkFieldQuad]

lemma u1BulkFieldQuad_smul (β r : ℝ) (f : PlaqZ4 →₀ ℝ) :
    u1BulkFieldQuad β (r • f) = r ^ 2 * u1BulkFieldQuad β f := by
  unfold u1BulkFieldQuad
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (fun _ _ => by simp)]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (fun _ _ => by simp)]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

lemma u1BulkFieldQuad_single (β a : ℝ) (p : PlaqZ4) :
    u1BulkFieldQuad β (Finsupp.single p a) = a ^ 2 * u1BulkFieldCorr β p p := by
  unfold u1BulkFieldQuad
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]; ring

lemma u1BulkFieldQuad_add {β : ℝ} (hβ : 0 < β) (f g : PlaqZ4 →₀ ℝ) :
    u1BulkFieldQuad β (f + g) =
      u1BulkFieldQuad β f + u1BulkFieldQuad β g +
        2 * (f.sum fun p a => g.sum fun q b => a * b * u1BulkFieldCorr β p q) := by
  let S := f.support ∪ g.support
  have hEval : ∀ h : PlaqZ4 →₀ ℝ, h.support ⊆ S →
      u1BulkFieldQuad β h = ∑ p ∈ S, ∑ q ∈ S, h p * h q * u1BulkFieldCorr β p q := fun h hS => by
    unfold u1BulkFieldQuad
    rw [Finsupp.sum_of_support_subset h hS _ (fun _ _ => by simp)]
    exact Finset.sum_congr rfl fun p _ =>
      Finsupp.sum_of_support_subset h hS _ (fun _ _ => by simp)
  have hCross : (f.sum fun p a => g.sum fun q b => a * b * u1BulkFieldCorr β p q) =
      ∑ p ∈ S, ∑ q ∈ S, f p * g q * u1BulkFieldCorr β p q := by
    rw [Finsupp.sum_of_support_subset f Finset.subset_union_left _ (fun _ _ => by simp)]
    exact Finset.sum_congr rfl fun p _ =>
      Finsupp.sum_of_support_subset g Finset.subset_union_right _ (fun _ _ => by simp)
  have hSwap : ∑ p ∈ S, ∑ q ∈ S, g p * f q * u1BulkFieldCorr β p q =
      ∑ p ∈ S, ∑ q ∈ S, f p * g q * u1BulkFieldCorr β p q := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [u1BulkFieldCorr_symm hβ q p]; ring
  rw [hEval (f + g) (Finsupp.support_add), hEval f Finset.subset_union_left,
    hEval g Finset.subset_union_right, hCross]
  have hExp : ∑ p ∈ S, ∑ q ∈ S, (f + g) p * (f + g) q * u1BulkFieldCorr β p q =
      (∑ p ∈ S, ∑ q ∈ S, f p * f q * u1BulkFieldCorr β p q) +
      (∑ p ∈ S, ∑ q ∈ S, g p * g q * u1BulkFieldCorr β p q) +
      (∑ p ∈ S, ∑ q ∈ S, f p * g q * u1BulkFieldCorr β p q) +
      (∑ p ∈ S, ∑ q ∈ S, g p * f q * u1BulkFieldCorr β p q) := by
    simp only [Finsupp.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hExp, hSwap]; ring

end BulkFieldCorr

/-! ### 2. Exact Finite-Box Fourier Representation & Centered-Box Convergence -/

section BoxToBulkLimit

/-- Bijection between box 2-directions `Dir 2` and ordered pairs `DirPair4`. -/
def dir2EquivDirPair4 : Dir 2 ≃ DirPair4 where
  toFun d :=
    have hNe : d.1.Nonempty := Finset.card_pos.mp (by rw [d.2]; omega)
    ⟨(d.1.min' hNe, d.1.max' hNe), by
      refine lt_of_le_of_ne (Finset.min'_le _ _ (Finset.max'_mem _ hNe)) fun hEq => ?_
      have hSub : d.1 ⊆ {d.1.min' hNe} := fun x hx =>
        Finset.mem_singleton.mpr (le_antisymm ((Finset.le_max' _ x hx).trans hEq.symm.le) (Finset.min'_le _ x hx))
      have hCard := Finset.card_le_card hSub
      rw [d.2, Finset.card_singleton] at hCard; omega⟩
  invFun p := ⟨{p.1.1, p.1.2}, Finset.card_pair p.2.ne⟩
  left_inv d := by
    apply Subtype.ext; ext x
    have hNe : d.1.Nonempty := Finset.card_pos.mp (by rw [d.2]; omega)
    have hLt : d.1.min' hNe < d.1.max' hNe := by
      refine lt_of_le_of_ne (Finset.min'_le _ _ (Finset.max'_mem _ hNe)) fun hEq => ?_
      have hSub : d.1 ⊆ {d.1.min' hNe} := fun y hy =>
        Finset.mem_singleton.mpr (le_antisymm ((Finset.le_max' _ y hy).trans hEq.symm.le) (Finset.min'_le _ y hy))
      have hCard := Finset.card_le_card hSub; rw [d.2, Finset.card_singleton] at hCard; omega
    have hSub : ({d.1.min' hNe, d.1.max' hNe} : Finset (Fin 4)) ⊆ d.1 := fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Finset.min'_mem _ hNe
      · rw [Finset.mem_singleton.mp hy']; exact Finset.max'_mem _ hNe
    have hEq := Finset.eq_of_subset_of_card_le hSub (by rw [d.2, Finset.card_pair hLt.ne])
    rw [← hEq]
  right_inv p := by
    apply Subtype.ext; apply Prod.ext
    · change ({p.1.1, p.1.2} : Finset (Fin 4)).min' (Finset.insert_nonempty _ _) = p.1.1
      refine le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
        (Finset.le_min' _ _ _ fun y hy => ?_)
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact le_rfl
      · rw [Finset.mem_singleton.mp hy']; exact p.2.le
    · change ({p.1.1, p.1.2} : Finset (Fin 4)).max' (Finset.insert_nonempty _ _) = p.1.2
      refine le_antisymm (Finset.max'_le _ _ _ fun y hy => ?_)
        (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact p.2.le
      · rw [Finset.mem_singleton.mp hy']

lemma dir2EquivDirPair4_mem_iff (d : Dir 2) (μ : Fin 4) :
    μ ∈ d.1 ↔ μ = (dir2EquivDirPair4 d).1.1 ∨ μ = (dir2EquivDirPair4 d).1.2 := by
  have h : ({(dir2EquivDirPair4 d).1.1, (dir2EquivDirPair4 d).1.2} : Finset (Fin 4)) = d.1 :=
    congrArg Subtype.val (dir2EquivDirPair4.symm_apply_apply d)
  rw [← h, Finset.mem_insert, Finset.mem_singleton]

/-- Ambient `ℤ⁴` plaquette associated to a box 2-cell `p : BoxCell L 2` in `[lo, lo + L)`. -/
def embedBoxCell2 (lo : SiteZ4) {L : Fin 4 → ℕ} (p : BoxCell L 2) : PlaqZ4 :=
  (dir2EquivDirPair4 p.1.1, fun ρ => lo ρ + (p.1.2 ρ).val)

lemma embedBoxCell2_injective (lo : SiteZ4) {L : Fin 4 → ℕ} :
    Function.Injective (embedBoxCell2 lo (L := L)) := fun p₁ p₂ hEq => by
  have hDir : p₁.1.1 = p₂.1.1 := dir2EquivDirPair4.injective (congrArg Prod.fst hEq)
  refine boxCell_ext (congrArg Subtype.val hDir) fun ρ => ?_
  have hv := congrFun (congrArg Prod.snd hEq) ρ
  dsimp only [embedBoxCell2] at hv; omega

/-- Ambient plaquette `p` lies inside the box `[lo, lo + L)`. -/
def PlaqInBoxU1 (lo : SiteZ4) (L : Fin 4 → ℕ) (p : PlaqZ4) : Prop :=
  ∀ ρ : Fin 4, lo ρ ≤ p.2 ρ ∧ p.2 ρ + (if ρ = p.1.1.1 ∨ ρ = p.1.1.2 then 1 else 0) < lo ρ + (L ρ : ℤ)

lemma embedBoxCell2_mem_plaqInBoxU1 (lo : SiteZ4) {L : Fin 4 → ℕ} (p : BoxCell L 2) :
    PlaqInBoxU1 lo L (embedBoxCell2 lo p) := fun ρ => by
  dsimp only [embedBoxCell2]
  have hLt := (p.1.2 ρ).isLt
  split_ifs with hρ
  · have hMem : ρ ∈ p.1.1.1 := (dir2EquivDirPair4_mem_iff p.1.1 ρ).mpr hρ
    have hB := p.2 ρ hMem; omega
  · omega

lemma exists_boxCell2_of_plaqInBoxU1 {lo : SiteZ4} {L : Fin 4 → ℕ} {p : PlaqZ4}
    (hIn : PlaqInBoxU1 lo L p) : ∃ q : BoxCell L 2, embedBoxCell2 lo q = p := by
  have hLt : ∀ ρ : Fin 4, (p.2 ρ - lo ρ).toNat < L ρ := fun ρ => by
    have := hIn ρ; split_ifs at this <;> omega
  have hB : ∀ μ ∈ (dir2EquivDirPair4.symm p.1).1, (p.2 μ - lo μ).toNat + 1 < L μ := fun μ hμ => by
    have hOr : μ = p.1.1.1 ∨ μ = p.1.1.2 := by simpa [dir2EquivDirPair4] using hμ
    have := hIn μ; rw [if_pos hOr] at this; omega
  refine ⟨⟨(dir2EquivDirPair4.symm p.1, fun ρ => ⟨(p.2 ρ - lo ρ).toNat, hLt ρ⟩), hB⟩, ?_⟩
  refine Prod.ext (dir2EquivDirPair4.apply_symm_apply p.1) (funext fun ρ => ?_)
  have := hIn ρ; dsimp only [embedBoxCell2]; omega

lemma plaqCurrentZ4_inBox {lo : SiteZ4} {L : Fin 4 → ℕ} {p : PlaqZ4}
    (hIn : PlaqInBoxU1 lo L p) : CurrentInBoxU1 lo L (plaqCurrentZ4 p).1 := fun e he => by
  have hne : plaqCurrentRaw p e ≠ 0 := Finsupp.mem_support_iff.mp he
  unfold plaqCurrentRaw at hne
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply] at hne
  have hCases : e = (p.1.1.1, p.2) ∨ e = (p.1.1.2, stepZ4 p.2 p.1.1.1) ∨
      e = (p.1.1.1, stepZ4 p.2 p.1.1.2) ∨ e = (p.1.1.2, p.2) := by
    by_contra hNot; push Not at hNot
    rcases hNot with ⟨h1, h2, h3, h4⟩
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4] at hne
  intro ρ; have hρ := hIn ρ
  rcases hCases with rfl | rfl | rfl | rfl
  · by_cases h1 : ρ = p.1.1.1
    · subst h1; simp only [↓reduceIte, true_or] at hρ ⊢; exact hρ
    · by_cases h2 : ρ = p.1.1.2
      · subst h2; simp only [h1, ↓reduceIte, or_true, add_zero] at hρ ⊢; omega
      · simp only [h1, h2, or_self, ↓reduceIte, add_zero] at hρ ⊢; exact hρ
  · by_cases h1 : ρ = p.1.1.1
    · subst h1; have hne12 : p.1.1.1 ≠ p.1.1.2 := p.1.2.ne
      simp only [stepZ4, Function.update_self, hne12, ↓reduceIte, add_zero]
      simp only [true_or, ↓reduceIte] at hρ; omega
    · by_cases h2 : ρ = p.1.1.2
      · subst h2; simp only [stepZ4, Function.update_of_ne h1, ↓reduceIte]
        simp only [or_true, ↓reduceIte] at hρ; omega
      · simp only [stepZ4, Function.update_of_ne h1, h2, ↓reduceIte, add_zero]
        simp only [h1, h2, or_self, ↓reduceIte, add_zero] at hρ; omega
  · by_cases h2 : ρ = p.1.1.2
    · subst h2; have hne21 : p.1.1.2 ≠ p.1.1.1 := p.1.2.ne'
      simp only [stepZ4, Function.update_self, hne21, ↓reduceIte, add_zero]
      simp only [or_true, ↓reduceIte] at hρ; omega
    · by_cases h1 : ρ = p.1.1.1
      · subst h1; simp only [stepZ4, Function.update_of_ne h2, ↓reduceIte]
        simp only [true_or, ↓reduceIte] at hρ; omega
      · simp only [stepZ4, Function.update_of_ne h2, h1, ↓reduceIte, add_zero]
        simp only [h1, h2, or_self, ↓reduceIte, add_zero] at hρ; omega
  · by_cases h2 : ρ = p.1.1.2
    · subst h2; simp only [↓reduceIte, or_true] at hρ ⊢; exact hρ
    · by_cases h1 : ρ = p.1.1.1
      · subst h1; simp only [h2, ↓reduceIte, true_or, add_zero] at hρ ⊢; omega
      · simp only [h1, h2, or_self, ↓reduceIte, add_zero] at hρ ⊢; exact hρ

lemma boxPlaqAngle_eq_plaqCurrent_sum (lo : SiteZ4) {L : Fin 4 → ℕ}
    (p : BoxCell L 2) (A : BoxConfig4D L) :
    boxPlaqAngle L A p =
      ∑ e : BoxCell L 1, restrictCurrentToBox lo L (plaqCurrentZ4 (embedBoxCell2 lo p)).1 e • A e := by
  let μ := (dir2EquivDirPair4 p.1.1).1.1
  let ν := (dir2EquivDirPair4 p.1.1).1.2
  have hlt : μ < ν := (dir2EquivDirPair4 p.1.1).2
  have hDirSet : p.1.1.1 = {μ, ν} := by
    ext x; exact (dir2EquivDirPair4_mem_iff p.1.1 x).trans (by simp [μ, ν])
  have hμMem : μ ∈ p.1.1.1 := by rw [hDirSet]; simp
  have hνMem : ν ∈ p.1.1.1 := by rw [hDirSet]; simp
  have hSignμ : orientSign μ p.1.1.1 = 1 := by
    unfold orientSign; rw [hDirSet]
    have hEmp : ({μ, ν} : Finset (Fin 4)).filter (fun σ => σ < μ) = ∅ := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and, not_lt]
      rintro (rfl | rfl) <;> [exact le_rfl; exact hlt.le]
    rw [hEmp, Finset.card_empty, pow_zero]
  have hSignν : orientSign ν p.1.1.1 = -1 := by
    unfold orientSign; rw [hDirSet]
    have hSing : ({μ, ν} : Finset (Fin 4)).filter (fun σ => σ < ν) = {μ} := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨rfl | rfl, h⟩; rfl; exact absurd h (lt_irrefl _), by rintro rfl; exact ⟨Or.inl rfl, hlt⟩⟩
    rw [hSing, Finset.card_singleton, pow_one]
  let e1 : BoxCell L 1 := boxFaceMinus p ν hνMem
  let e2 : BoxCell L 1 := boxFacePlus p μ hμMem
  let e3 : BoxCell L 1 := boxFacePlus p ν hνMem
  let e4 : BoxCell L 1 := boxFaceMinus p μ hμMem
  have hLHS : boxPlaqAngle L A p = A e1 + A e2 - A e3 - A e4 := by
    unfold boxPlaqAngle
    have hSub : ∀ ρ : Fin 4, ρ ∉ ({μ, ν} : Finset (Fin 4)) →
        (if h : ρ ∈ p.1.1.1 then orientSign ρ p.1.1.1 • (A (boxFacePlus p ρ h) - A (boxFaceMinus p ρ h)) else 0) = 0 := by
      intro ρ hρ; rw [dif_neg (by rwa [hDirSet])]
    rw [← Finset.sum_subset (Finset.subset_univ ({μ, ν} : Finset (Fin 4))) (fun ρ _ hρ => hSub ρ hρ),
      Finset.sum_pair hlt.ne, dif_pos hμMem, dif_pos hνMem, hSignμ, hSignν]
    simp only [neg_smul, one_smul, e1, e2, e3, e4]; abel
  have hEmb1 : embedBoxCell1 lo e1 = (μ, (embedBoxCell2 lo p).2) := by
    refine Prod.ext ?_ (funext fun ρ => rfl)
    apply dir1Equiv.injective; dsimp only [embedBoxCell1]; rw [dir1Equiv.apply_symm_apply]; apply Subtype.ext
    change p.1.1.1.erase ν = {μ}; rw [hDirSet, Finset.erase_insert_of_ne hlt.ne, Finset.erase_singleton]; rfl
  have hEmb2 : embedBoxCell1 lo e2 = (ν, stepZ4 (embedBoxCell2 lo p).2 μ) := by
    refine Prod.ext ?_ (funext fun ρ => ?_)
    · apply dir1Equiv.injective; dsimp only [embedBoxCell1]; rw [dir1Equiv.apply_symm_apply]; apply Subtype.ext
      change p.1.1.1.erase μ = {ν}; rw [hDirSet, Finset.erase_insert (by simp [hlt.ne])]
    · by_cases hρ : ρ = μ
      · subst hρ; simp [embedBoxCell1, embedBoxCell2, e2, boxFacePlus, stepZ4]; ring
      · simp [embedBoxCell1, embedBoxCell2, e2, boxFacePlus, stepZ4, hρ]
  have hEmb3 : embedBoxCell1 lo e3 = (μ, stepZ4 (embedBoxCell2 lo p).2 ν) := by
    refine Prod.ext ?_ (funext fun ρ => ?_)
    · apply dir1Equiv.injective; dsimp only [embedBoxCell1]; rw [dir1Equiv.apply_symm_apply]; apply Subtype.ext
      change p.1.1.1.erase ν = {μ}; rw [hDirSet, Finset.erase_insert_of_ne hlt.ne, Finset.erase_singleton]; rfl
    · by_cases hρ : ρ = ν
      · subst hρ; simp [embedBoxCell1, embedBoxCell2, e3, boxFacePlus, stepZ4]; ring
      · simp [embedBoxCell1, embedBoxCell2, e3, boxFacePlus, stepZ4, hρ]
  have hEmb4 : embedBoxCell1 lo e4 = (ν, (embedBoxCell2 lo p).2) := by
    refine Prod.ext ?_ (funext fun ρ => rfl)
    apply dir1Equiv.injective; dsimp only [embedBoxCell1]; rw [dir1Equiv.apply_symm_apply]; apply Subtype.ext
    change p.1.1.1.erase μ = {ν}; rw [hDirSet, Finset.erase_insert (by simp [hlt.ne])]
  have hSumSing : ∀ (e₀ : BoxCell L 1) (c : ℤ),
      (∑ e : BoxCell L 1, (Finsupp.single (embedBoxCell1 lo e₀) c (embedBoxCell1 lo e)) • A e) = c • A e₀ := fun e₀ c => by
    rw [Finset.sum_eq_single e₀]
    · simp
    · intro e _ hne
      have hne' : embedBoxCell1 lo e₀ ≠ embedBoxCell1 lo e := fun h => hne (embedBoxCell1_injective lo h).symm
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hLHS]
  have hRaw : ∀ e : BoxCell L 1,
      restrictCurrentToBox lo L (plaqCurrentZ4 (embedBoxCell2 lo p)).1 e • A e =
        Finsupp.single (embedBoxCell1 lo e1) (1 : ℤ) (embedBoxCell1 lo e) • A e +
        Finsupp.single (embedBoxCell1 lo e2) (1 : ℤ) (embedBoxCell1 lo e) • A e -
        Finsupp.single (embedBoxCell1 lo e3) (1 : ℤ) (embedBoxCell1 lo e) • A e -
        Finsupp.single (embedBoxCell1 lo e4) (1 : ℤ) (embedBoxCell1 lo e) • A e := fun e => by
    have hCur : (plaqCurrentZ4 (embedBoxCell2 lo p)).1 =
        (Finsupp.single (embedBoxCell1 lo e1) (1 : ℤ) +
         Finsupp.single (embedBoxCell1 lo e2) (1 : ℤ) -
         Finsupp.single (embedBoxCell1 lo e3) (1 : ℤ) -
         Finsupp.single (embedBoxCell1 lo e4) (1 : ℤ) : CurrentZ4) := by
      rw [hEmb1, hEmb2, hEmb3, hEmb4]; rfl
    unfold restrictCurrentToBox; rw [hCur]
    simp only [Finsupp.sub_apply, Finsupp.add_apply, sub_zsmul, add_zsmul]; abel
  simp_rw [hRaw]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hSumSing e1 1, hSumSing e2 1, hSumSing e3 1, hSumSing e4 1,
    one_zsmul, one_zsmul, one_zsmul, one_zsmul]

private lemma u1Char_finset_sum {ι : Type*} (s : Finset ι) (k : ℤ) (g : ι → U1) :
    u1Char k (∑ i ∈ s, g i) = ∏ i ∈ s, u1Char k (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    change u1Char k ((0 : ℝ) : U1) = 1
    rw [u1Char_coe]; simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, u1Char_add, ih]

lemma u1Char_boxPlaqAngle_mul (lo : SiteZ4) {L : Fin 4 → ℕ}
    (p q : BoxCell L 2) (m n : ℤ) (A : BoxConfig4D L) :
    u1Char m (boxPlaqAngle L A p) * u1Char n (boxPlaqAngle L A q) =
      boxWilsonLoop L 1 (restrictCurrentToBox lo L
        (m • plaqCurrentZ4 (embedBoxCell2 lo p) + n • plaqCurrentZ4 (embedBoxCell2 lo q)).1) A := by
  have hOne : ∀ (r : BoxCell L 2) (k : ℤ),
      u1Char k (boxPlaqAngle L A r) =
        ∏ e : BoxCell L 1, u1Char (k * restrictCurrentToBox lo L (plaqCurrentZ4 (embedBoxCell2 lo r)).1 e) (A e) := fun r k => by
    rw [boxPlaqAngle_eq_plaqCurrent_sum lo r A, u1Char_finset_sum]
    exact Finset.prod_congr rfl fun e _ => by rw [u1Char_zsmul]
  rw [hOne p m, hOne q n, ← Finset.prod_mul_distrib]
  unfold boxWilsonLoop
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← u1Char_add_charge]
  congr 1
  simp only [restrictCurrentToBox, AddSubgroup.coe_add, AddSubgroup.coe_zsmul,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring

/-- Restrict an ambient finitely supported real 2-form `f : PlaqZ4 →₀ ℝ` to a box 2-cochain. -/
def restrict2FormToBox (lo : SiteZ4) (L : Fin 4 → ℕ) (f : PlaqZ4 →₀ ℝ) : BCochain ℝ L 2 :=
  fun p => f (embedBoxCell2 lo p)

/-- **Exact Finite-Box Fourier Series for the Villain Field-Strength Quadratic Expectation.** -/
theorem boxFieldQuadExpect_eq_tsum (lo : SiteZ4) (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β)
    (f : PlaqZ4 →₀ ℝ) (hIn : ∀ p ∈ f.support, PlaqInBoxU1 lo L p) :
    boxFieldQuadExpect L β (restrict2FormToBox lo L f) =
      f.sum fun p a => f.sum fun q b => a * b *
        (∑' mn : ℤ × ℤ,
          villainFieldFourierCoeff β mn.1 * villainFieldFourierCoeff β mn.2 *
            (u1CurrentBoxExpect lo L (mn.1 • plaqCurrentZ4 p + mn.2 • plaqCurrentZ4 q).1 β : ℂ)).re := by
  have hZpos : 0 < boxVillainZ L β := boxVillainZ_pos L hβ
  have hContW : Continuous (boxVillainWeight L β) :=
    continuous_finsetProd _ fun p _ => (continuous_villainWeightU1 hβ).comp (continuous_boxPlaqAngle L p)
  have hPair : ∀ p q : BoxCell L 2,
      (∫ A : BoxConfig4D L,
          boxFieldStrength L β p A * boxFieldStrength L β q A * boxVillainWeight L β A ∂(μBox4D L)) /
        boxVillainZ L β =
      (∑' mn : ℤ × ℤ,
        villainFieldFourierCoeff β mn.1 * villainFieldFourierCoeff β mn.2 *
          (u1CurrentBoxExpect lo L
            (mn.1 • plaqCurrentZ4 (embedBoxCell2 lo p) + mn.2 • plaqCurrentZ4 (embedBoxCell2 lo q)).1 β : ℂ)).re := fun p q => by
    let term : (ℤ × ℤ) → BoxConfig4D L → ℂ := fun mn A =>
      villainFieldFourierCoeff β mn.1 * villainFieldFourierCoeff β mn.2 *
        (u1Char mn.1 (boxPlaqAngle L A p) * u1Char mn.2 (boxPlaqAngle L A q)) *
        (boxVillainWeight L β A : ℂ)
    have hPt : ∀ A : BoxConfig4D L,
        ((boxFieldStrength L β p A * boxFieldStrength L β q A * boxVillainWeight L β A : ℝ) : ℂ) =
          ∑' mn : ℤ × ℤ, term mn A := fun A => by
      have hp := (hasSum_villainFieldStrengthU1_fourier hβ (boxPlaqAngle L A p)).tsum_eq.symm
      have hq := (hasSum_villainFieldStrengthU1_fourier hβ (boxPlaqAngle L A q)).tsum_eq.symm
      have hSp : Summable (fun m : ℤ => ‖villainFieldFourierCoeff β m * u1Char m (boxPlaqAngle L A p)‖) :=
        (summable_norm_villainFieldFourierCoeff hβ).congr fun m => by rw [norm_mul, norm_u1Char, mul_one]
      have hSq : Summable (fun n : ℤ => ‖villainFieldFourierCoeff β n * u1Char n (boxPlaqAngle L A q)‖) :=
        (summable_norm_villainFieldFourierCoeff hβ).congr fun n => by rw [norm_mul, norm_u1Char, mul_one]
      push_cast
      change ((villainFieldStrengthU1 β (boxPlaqAngle L A p) : ℂ) *
        (villainFieldStrengthU1 β (boxPlaqAngle L A q) : ℂ)) * (boxVillainWeight L β A : ℂ) = _
      rw [hp, hq, tsum_mul_tsum_of_summable_norm hSp hSq, ← tsum_mul_right]
      exact tsum_congr fun mn => by dsimp only [term]; ring
    obtain ⟨A₀, _, hMax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hContW.continuousOn
    let M : ℝ := boxVillainWeight L β A₀
    have hM0 : 0 ≤ M := (boxVillainWeight_pos L hβ A₀).le
    have hM : ∀ A : BoxConfig4D L, boxVillainWeight L β A ≤ M := fun A => hMax (Set.mem_univ A)
    have hSwap : (∫ A : BoxConfig4D L, ∑' mn : ℤ × ℤ, term mn A ∂(μBox4D L)) =
        ∑' mn : ℤ × ℤ, ∫ A : BoxConfig4D L, term mn A ∂(μBox4D L) := by
      refine integral_tsum (fun mn => ?_) ?_
      · exact ((((continuous_u1Char mn.1).comp (continuous_boxPlaqAngle L p)).mul
          ((continuous_u1Char mn.2).comp (continuous_boxPlaqAngle L q))).const_mul _ |>.mul
          (Complex.continuous_ofReal.comp hContW)).aestronglyMeasurable
      · have hEach : ∀ mn : ℤ × ℤ, (∫⁻ A : BoxConfig4D L, ‖term mn A‖ₑ ∂(μBox4D L)) ≤
            ENNReal.ofReal (‖villainFieldFourierCoeff β mn.1 * villainFieldFourierCoeff β mn.2‖ * M) := fun mn => by
          calc ∫⁻ A : BoxConfig4D L, ‖term mn A‖ₑ ∂(μBox4D L)
              ≤ ∫⁻ _A : BoxConfig4D L, ENNReal.ofReal (‖villainFieldFourierCoeff β mn.1 * villainFieldFourierCoeff β mn.2‖ * M) ∂(μBox4D L) := by
                refine lintegral_mono fun A => ?_
                rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
                dsimp only [term]
                rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_u1Char, norm_u1Char, mul_one, mul_one,
                  Complex.norm_real, Real.norm_of_nonneg (boxVillainWeight_pos L hβ A).le, ← norm_mul]
                exact mul_le_mul_of_nonneg_left (hM A) (norm_nonneg _)
            _ = ENNReal.ofReal (‖villainFieldFourierCoeff β mn.1 * villainFieldFourierCoeff β mn.2‖ * M) := by simp
        refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hEach)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) hM0)
          ((summable_norm_fourierProd hβ).mul_right M)]
        exact ENNReal.ofReal_ne_top
    have hC : ((∫ A : BoxConfig4D L,
          boxFieldStrength L β p A * boxFieldStrength L β q A * boxVillainWeight L β A ∂(μBox4D L) : ℝ) : ℂ) /
        (boxVillainZ L β : ℂ) =
      ∑' mn : ℤ × ℤ, villainFieldFourierCoeff β mn.1 * villainFieldFourierCoeff β mn.2 *
        (u1CurrentBoxExpect lo L
          (mn.1 • plaqCurrentZ4 (embedBoxCell2 lo p) + mn.2 • plaqCurrentZ4 (embedBoxCell2 lo q)).1 β : ℂ) := by
      have hOfReal : ((∫ A : BoxConfig4D L,
          boxFieldStrength L β p A * boxFieldStrength L β q A * boxVillainWeight L β A ∂(μBox4D L) : ℝ) : ℂ) =
          ∫ A : BoxConfig4D L, ∑' mn : ℤ × ℤ, term mn A ∂(μBox4D L) := by
        simp_rw [← hPt, ← RCLike.ofReal_eq_complex_ofReal]
        rw [integral_ofReal, RCLike.ofReal_eq_complex_ofReal]
      rw [hOfReal, hSwap, ← tsum_div_const]
      refine tsum_congr fun mn => ?_
      have hInCur : CurrentInBoxU1 lo L
          (mn.1 • plaqCurrentZ4 (embedBoxCell2 lo p) + mn.2 • plaqCurrentZ4 (embedBoxCell2 lo q)).1 := by
        intro e he
        rcases Finset.mem_union.mp (Finsupp.support_add he) with h1 | h2
        · exact plaqCurrentZ4_inBox (embedBoxCell2_mem_plaqInBoxU1 lo p) e (Finsupp.support_smul h1)
        · exact plaqCurrentZ4_inBox (embedBoxCell2_mem_plaqInBoxU1 lo q) e (Finsupp.support_smul h2)
      have hInt : (∫ A : BoxConfig4D L, term mn A ∂(μBox4D L)) / (boxVillainZ L β : ℂ) =
          villainFieldFourierCoeff β mn.1 * villainFieldFourierCoeff β mn.2 *
            boxVillainWilsonExpect L β 1 (restrictCurrentToBox lo L
              (mn.1 • plaqCurrentZ4 (embedBoxCell2 lo p) + mn.2 • plaqCurrentZ4 (embedBoxCell2 lo q)).1) := by
        unfold boxVillainWilsonExpect
        have hEqInt : (∫ A : BoxConfig4D L, term mn A ∂(μBox4D L)) =
            (villainFieldFourierCoeff β mn.1 * villainFieldFourierCoeff β mn.2) *
              ∫ A : BoxConfig4D L, boxWilsonLoop L 1 (restrictCurrentToBox lo L
                (mn.1 • plaqCurrentZ4 (embedBoxCell2 lo p) + mn.2 • plaqCurrentZ4 (embedBoxCell2 lo q)).1) A *
                (boxVillainWeight L β A : ℂ) ∂(μBox4D L) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
          dsimp only [term]; rw [u1Char_boxPlaqAngle_mul lo p q mn.1 mn.2 A]; ring
        rw [hEqInt, mul_div_assoc]
      rw [hInt, boxVillainWilsonExpect_eq_ofReal]
      unfold u1CurrentBoxExpect; rw [if_pos hInCur]
    have hRe := congrArg Complex.re hC
    rw [← Complex.ofReal_div, Complex.ofReal_re] at hRe
    exact hRe
  have hQuadExp : boxFieldQuadExpect L β (restrict2FormToBox lo L f) =
      ∑ p : BoxCell L 2, ∑ q : BoxCell L 2,
        f (embedBoxCell2 lo p) * f (embedBoxCell2 lo q) *
          ((∫ A : BoxConfig4D L,
              boxFieldStrength L β p A * boxFieldStrength L β q A * boxVillainWeight L β A ∂(μBox4D L)) /
            boxVillainZ L β) := by
    unfold boxFieldQuadExpect restrict2FormToBox
    have hSq : ∀ A : BoxConfig4D L,
        (∑ p : BoxCell L 2, f (embedBoxCell2 lo p) * boxFieldStrength L β p A) ^ 2 * boxVillainWeight L β A =
          ∑ p : BoxCell L 2, ∑ q : BoxCell L 2,
            (f (embedBoxCell2 lo p) * f (embedBoxCell2 lo q)) *
              (boxFieldStrength L β p A * boxFieldStrength L β q A * boxVillainWeight L β A) := fun A => by
      rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hSq]
    rw [integral_finsetSum (f := fun p A => ∑ q : BoxCell L 2,
          (f (embedBoxCell2 lo p) * f (embedBoxCell2 lo q)) *
            (boxFieldStrength L β p A * boxFieldStrength L β q A * boxVillainWeight L β A)) _ fun p _ =>
      (continuous_finsetSum _ fun q _ => (((continuous_boxFieldStrength L hβ p).mul
        (continuous_boxFieldStrength L hβ q)).mul hContW).const_mul _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _), Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum (f := fun q A =>
          (f (embedBoxCell2 lo p) * f (embedBoxCell2 lo q)) *
            (boxFieldStrength L β p A * boxFieldStrength L β q A * boxVillainWeight L β A)) _ fun q _ =>
      ((((continuous_boxFieldStrength L hβ p).mul (continuous_boxFieldStrength L hβ q)).mul
        hContW).const_mul _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _), Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_const_mul, mul_div_assoc]
  rw [hQuadExp]
  simp_rw [hPair]
  let G : PlaqZ4 → PlaqZ4 → ℝ := fun p q =>
    (∑' mn : ℤ × ℤ,
      villainFieldFourierCoeff β mn.1 * villainFieldFourierCoeff β mn.2 *
        (u1CurrentBoxExpect lo L (mn.1 • plaqCurrentZ4 p + mn.2 • plaqCurrentZ4 q).1 β : ℂ)).re
  have hSumMatch : ∀ (H : PlaqZ4 → ℝ), (∀ p, p ∉ f.support → H p = 0) →
      (∑ p : BoxCell L 2, H (embedBoxCell2 lo p)) = ∑ p ∈ f.support, H p := fun H hH => by
    rw [← Finset.sum_image (g := embedBoxCell2 lo) (fun _ _ _ _ h => embedBoxCell2_injective lo h)]
    refine (Finset.sum_subset_zero_on_sdiff (fun p hp => ?_) (fun p hp => hH p (Finset.mem_sdiff.mp hp).2) (fun _ _ => rfl)).symm
    obtain ⟨q, rfl⟩ := exists_boxCell2_of_plaqInBoxU1 (hIn p hp)
    exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
  change (∑ p : BoxCell L 2, ∑ q : BoxCell L 2, f (embedBoxCell2 lo p) * f (embedBoxCell2 lo q) * G (embedBoxCell2 lo p) (embedBoxCell2 lo q)) =
    ∑ p ∈ f.support, ∑ q ∈ f.support, f p * f q * G p q
  rw [hSumMatch (fun p => ∑ q : BoxCell L 2, f p * f (embedBoxCell2 lo q) * G p (embedBoxCell2 lo q))
    (fun p hp => Finset.sum_eq_zero fun q _ => by rw [Finsupp.notMem_support_iff.mp hp]; ring)]
  exact Finset.sum_congr rfl fun p _ =>
    hSumMatch (fun q => f p * f q * G p q) (fun q hq => by rw [Finsupp.notMem_support_iff.mp hq]; ring)

/-- **Infinite-Volume Convergence of Field-Strength Quadratic Expectations (`∀ β > 0`):**
For every finitely supported real 2-form `f : PlaqZ4 →₀ ℝ`, `boxFieldQuadExpect` on centered cubes
`[-n, n]⁴` converges to `u1BulkFieldQuad β f` as `n → ∞`. -/
theorem tendsto_boxFieldQuadExpect_centeredBox {β : ℝ} (hβ : 0 < β) (f : PlaqZ4 →₀ ℝ) :
    Tendsto (fun n : ℕ =>
        boxFieldQuadExpect (centeredBoxL n) β (restrict2FormToBox (centeredBoxLo n) (centeredBoxL n) f))
      atTop (𝓝 (u1BulkFieldQuad β f)) := by
  let M : ℕ := f.support.sup fun p => (Finset.univ : Finset (Fin 4)).sup fun ρ => max (-p.2 ρ).toNat (p.2 ρ + 2).toNat
  have hInEv : ∀ n : ℕ, M + 1 ≤ n → ∀ p ∈ f.support, PlaqInBoxU1 (centeredBoxLo n) (centeredBoxL n) p := by
    intro n hn p hp ρ
    have hLe : max (-p.2 ρ).toNat (p.2 ρ + 2).toNat ≤ M :=
      (Finset.le_sup (f := fun σ : Fin 4 => max (-p.2 σ).toNat (p.2 σ + 2).toNat) (Finset.mem_univ ρ)).trans
        (Finset.le_sup (f := fun q : PlaqZ4 => (Finset.univ : Finset (Fin 4)).sup fun σ => max (-q.2 σ).toNat (q.2 σ + 2).toNat) hp)
    simp only [centeredBoxLo, centeredBoxL, isoL]; split_ifs <;> omega
  have hPairLim : ∀ p q : PlaqZ4, Tendsto (fun n : ℕ =>
        (∑' mn : ℤ × ℤ, villainFieldFourierCoeff β mn.1 * villainFieldFourierCoeff β mn.2 *
          (u1CurrentBoxExpect (centeredBoxLo n) (centeredBoxL n) (mn.1 • plaqCurrentZ4 p + mn.2 • plaqCurrentZ4 q).1 β : ℂ)).re)
        atTop (𝓝 (u1BulkFieldCorr β p q)) := fun p q => by
    refine Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_tsum_of_dominated_convergence (summable_norm_fourierProd hβ) (fun mn =>
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_u1CurrentBoxExpect_centeredBox _ hβ)).const_mul _)
        (Eventually.of_forall fun n mn => ?_))
    have hB := u1CurrentBoxExpect_bounds (centeredBoxLo n) (centeredBoxL n) (mn.1 • plaqCurrentZ4 p + mn.2 • plaqCurrentZ4 q).1 hβ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hB.1]
    exact mul_le_of_le_one_right (norm_nonneg _) hB.2
  have hLimSum : Tendsto (fun n : ℕ => f.sum fun p a => f.sum fun q b => a * b *
        (∑' mn : ℤ × ℤ, villainFieldFourierCoeff β mn.1 * villainFieldFourierCoeff β mn.2 *
          (u1CurrentBoxExpect (centeredBoxLo n) (centeredBoxL n) (mn.1 • plaqCurrentZ4 p + mn.2 • plaqCurrentZ4 q).1 β : ℂ)).re)
      atTop (𝓝 (u1BulkFieldQuad β f)) := by
    unfold u1BulkFieldQuad Finsupp.sum
    exact tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => (hPairLim p q).const_mul _
  refine hLimSum.congr' ((eventually_ge_atTop (M + 1)).mono fun n hn =>
    (boxFieldQuadExpect_eq_tsum (centeredBoxLo n) (centeredBoxL n) hβ f (hInEv n hn)).symm)

/-- Infinite-volume Villain field-strength quadratic form is positive semidefinite (`∀ β > 0`). -/
theorem u1BulkFieldQuad_nonneg {β : ℝ} (hβ : 0 < β) (f : PlaqZ4 →₀ ℝ) :
    0 ≤ u1BulkFieldQuad β f :=
  ge_of_tendsto (tendsto_boxFieldQuadExpect_centeredBox hβ f)
    (Eventually.of_forall fun n => boxFieldQuadExpect_nonneg (centeredBoxL n) hβ _)

end BoxToBulkLimit

end
end SymmetryPhysics.LatticeGauge.U1NoMassGap
