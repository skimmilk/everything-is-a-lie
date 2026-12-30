/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop.FoldedGreenConv
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftDualEnergy4D

/-!
# Uniform-in-`(N, R, T)` Pointwise Green's Bound for Arbitrary-Size Dual Rectangular Loops

Constructs the `R × T` dual rectangular surface `dualRectSurfaceZ4 R T : Current2Z4` (primal
`(0, 1)`-plaquettes stacked along directions `(2, 3)` over `[0, R) × [0, T)`) whose exterior
coboundary `coboundary2Z4 (dualRectSurfaceZ4 R T)` is a closed 1D dual loop of exact perimeter
`2 * (R + T)` with unit charges `±1`, and proves a universal `(N, R, T)`-independent `ℓ^∞` bound
on the finite-box Green's solution `op3Inv`:

1. `coboundary2Z4_dualRectSurfaceZ4`, `dualRectSurfaceZ4_unit_coboundary`,
   `card_coboundary2Z4Supp_dualRectSurfaceZ4`, `surfaceNormSqZ4_dualRectSurfaceZ4`:
   exact geometry of `dualRectSurfaceZ4 R T` (`area = R * T`, `perimeter = 2 * (R + T)`, unit `±1`
   boundary charges on 4 straight segments).
2. `sum_inv_sq_add_one_torus_le`: for every `M ≥ 1`, `z₀ : ZMod M`, and `s : Finset (ZMod M)`,
   `∑ z ∈ s, 1 / ((torusDist1D M (z₀ - z) : ℝ)² + 1) ≤ 4`.
3. `abs_op3Inv_dualRectSurface_le_const`: for EVERY `R ≥ 1`, `T ≥ 1`, `lo : SiteZ4`, `N ≥ 2`,
   and EVERY `c : BoxCell (isoL N) 3`:
   `|(op3Inv (isoL N) (bd2ToW3 (isoL N) (intToReal2 (restrictSurfaceToBox lo (isoL N) (dualRectSurfaceZ4 R T))))).1.ofLp c| ≤ rectGreenConst`
   with `rectGreenConst := 231168`, strictly independent of `N`, `R`, and `T`.
-/

open scoped Real BigOperators

namespace SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1NoMassGap
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
open SymmetryPhysics.LatticeGauge.U1ThooftDuality

noncomputable section

/-! ### 1. Dual Rectangular Surface `dualRectSurfaceZ4 R T` and Its Exact Coboundary -/

section DualRectSurface

/-- Primal `(0, 1)` plaquette direction (dual to the `(2, 3)` plane). -/
def dir01 : DirPair4 := ⟨((0 : Fin 4), (1 : Fin 4)), by decide⟩

/-- Site `(0, 0, a, b) ∈ ℤ⁴` in the dual `(2, 3)` plane. -/
def dualRectSite (a b : ℤ) : SiteZ4 :=
  fun σ => if σ = 2 then a else if σ = 3 then b else 0

/-- Primal `(0, 1)` plaquette at `(0, 0, a, b)`. -/
def dualRectPlaq (a b : ℤ) : PlaqZ4 :=
  (dir01, dualRectSite a b)

/-- Dual `R × T` rectangular surface `Σ_{R, T} : Current2Z4` formed by primal `(0, 1)`-plaquettes
at `(0, 0, a, b)` for `0 ≤ a < R` and `0 ≤ b < T`. Its dual coboundary `d₂ Σ_{R, T}` is a closed
1D dual rectangle of side lengths `R` and `T` and exact perimeter `2 * (R + T)`. -/
def dualRectSurfaceZ4 (R T : ℕ) : Current2Z4 :=
  ∑ a ∈ Finset.range R, ∑ b ∈ Finset.range T, Finsupp.single (dualRectPlaq (a : ℤ) (b : ℤ)) (1 : ℤ)

private lemma dualRectPlaq_inj {a₁ b₁ a₂ b₂ : ℤ}
    (h : dualRectPlaq a₁ b₁ = dualRectPlaq a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h2 := congrFun (congrArg Prod.snd h) (2 : Fin 4)
  have h3 := congrFun (congrArg Prod.snd h) (3 : Fin 4)
  simp [dualRectPlaq, dualRectSite] at h2 h3
  exact ⟨h2, h3⟩

lemma dualRectSurfaceZ4_apply (R T : ℕ) (p : PlaqZ4) :
    dualRectSurfaceZ4 R T p =
      if p.1 = dir01 ∧ p.2 0 = 0 ∧ p.2 1 = 0 ∧
         0 ≤ p.2 2 ∧ p.2 2 < (R : ℤ) ∧ 0 ≤ p.2 3 ∧ p.2 3 < (T : ℤ)
      then 1 else 0 := by
  unfold dualRectSurfaceZ4
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  split_ifs with h
  · obtain ⟨hDir, h0, h1, h20, h2R, h30, h3T⟩ := h
    have hp : dualRectPlaq ((p.2 2).toNat : ℤ) ((p.2 3).toNat : ℤ) = p := by
      refine Prod.ext hDir.symm (funext fun σ => ?_)
      have hσ : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by omega
      rcases hσ with rfl | rfl | rfl | rfl <;> simp [dualRectPlaq, dualRectSite, h0, h1] <;> omega
    rw [Finset.sum_eq_single (p.2 2).toNat
      (fun a _ hne => Finset.sum_eq_zero fun b _ => if_neg fun hEq => hne (by
        have h2 := congrFun (congrArg Prod.snd hEq) (2 : Fin 4)
        simp [dualRectPlaq, dualRectSite] at h2; omega))
      (fun hMem => absurd (Finset.mem_range.mpr (by omega)) hMem),
      Finset.sum_eq_single (p.2 3).toNat
      (fun b _ hne => if_neg fun hEq => hne (by
        have h3 := congrFun (congrArg Prod.snd hEq) (3 : Fin 4)
        simp [dualRectPlaq, dualRectSite] at h3; omega))
      (fun hMem => absurd (Finset.mem_range.mpr (by omega)) hMem),
      if_pos hp]
  · refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => if_neg fun hEq => h ?_
    rw [← hEq]
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
    simp only [dualRectPlaq, dualRectSite, Fin.reduceEq, ↓reduceIte, true_and]
    exact ⟨by omega, by omega, by omega, by omega⟩

lemma dualRectSurfaceZ4_support (R T : ℕ) :
    (dualRectSurfaceZ4 R T).support =
      (Finset.range R ×ˢ Finset.range T).image fun ab => dualRectPlaq (ab.1 : ℤ) (ab.2 : ℤ) := by
  ext p; rw [Finsupp.mem_support_iff, dualRectSurfaceZ4_apply, Finset.mem_image]
  constructor
  · intro hne
    have h : p.1 = dir01 ∧ p.2 0 = 0 ∧ p.2 1 = 0 ∧
        0 ≤ p.2 2 ∧ p.2 2 < (R : ℤ) ∧ 0 ≤ p.2 3 ∧ p.2 3 < (T : ℤ) := by
      by_contra hNot; exact hne (if_neg hNot)
    obtain ⟨hDir, h0, h1, h20, h2R, h30, h3T⟩ := h
    refine ⟨((p.2 2).toNat, (p.2 3).toNat),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
    refine Prod.ext hDir.symm (funext fun σ => ?_)
    have hσ : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by omega
    rcases hσ with rfl | rfl | rfl | rfl <;> simp [dualRectPlaq, dualRectSite, h0, h1] <;> omega
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
    rw [if_pos (by simp only [dualRectPlaq, dualRectSite, Fin.reduceEq, ↓reduceIte, true_and]; omega)]
    decide

/-- Exact area `surfaceNormSqZ4 (dualRectSurfaceZ4 R T) = R * T`. -/
theorem surfaceNormSqZ4_dualRectSurfaceZ4 (R T : ℕ) :
    surfaceNormSqZ4 (dualRectSurfaceZ4 R T) = (R : ℝ) * (T : ℝ) := by
  unfold surfaceNormSqZ4
  rw [dualRectSurfaceZ4_support, Finset.sum_image (fun ab₁ _ ab₂ _ h => by
    obtain ⟨h1, h2⟩ := dualRectPlaq_inj h
    exact Prod.ext (Int.ofNat.inj h1) (Int.ofNat.inj h2))]
  have hEach : ∀ ab ∈ Finset.range R ×ˢ Finset.range T,
      (dualRectSurfaceZ4 R T (dualRectPlaq (ab.1 : ℤ) (ab.2 : ℤ)) : ℝ) ^ 2 = 1 := fun ⟨a, b⟩ hab => by
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
    rw [dualRectSurfaceZ4_apply,
      if_pos (by simp only [dualRectPlaq, dualRectSite, Fin.reduceEq, ↓reduceIte, true_and]; omega)]
    norm_num
  rw [Finset.sum_congr rfl hEach, Finset.sum_const, Finset.card_product, Finset.card_range,
    Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_mul]

private lemma dir2ToPlaqZ4_dir_eq_dir01_iff (I : Dir 2) (v : SiteZ4) :
    (dir2ToPlaqZ4 I v).1 = dir01 ↔ I.1 = ({0, 1} : Finset (Fin 4)) := by
  constructor
  · intro h
    have hNe : I.1.Nonempty := Finset.card_pos.mp (by rw [I.2]; omega)
    have hMin : I.1.min' hNe = 0 := congrArg (fun d : DirPair4 => d.1.1) h
    have hMax : I.1.max' hNe = 1 := congrArg (fun d : DirPair4 => d.1.2) h
    have hSub : ({0, 1} : Finset (Fin 4)) ⊆ I.1 := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hMin ▸ Finset.min'_mem _ hNe
      · exact (Finset.mem_singleton.mp hx') ▸ (hMax ▸ Finset.max'_mem _ hNe)
    exact (Finset.eq_of_subset_of_card_le hSub (by rw [I.2]; decide)).symm
  · intro hI
    have hNe : I.1.Nonempty := Finset.card_pos.mp (by rw [I.2]; omega)
    have hMin : I.1.min' hNe = 0 :=
      le_antisymm (Finset.min'_le _ 0 (by rw [hI]; decide)) (Finset.le_min' _ _ _ fun x _ => Fin.zero_le x)
    have hMax : I.1.max' hNe = 1 :=
      le_antisymm (Finset.max'_le _ _ _ fun x hx => by
        rw [hI] at hx
        have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp at hx ⊢)
        (Finset.le_max' _ 1 (by rw [hI]; decide))
    exact Subtype.ext (Prod.ext hMin hMax)

private lemma dualRectSurfaceZ4_dir2ToPlaq {R T : ℕ} {I : Dir 2} (hI : I.1 = {0, 1}) (v : SiteZ4) :
    dualRectSurfaceZ4 R T (dir2ToPlaqZ4 I v) =
      if v 0 = 0 ∧ v 1 = 0 ∧ 0 ≤ v 2 ∧ v 2 < (R : ℤ) ∧ 0 ≤ v 3 ∧ v 3 < (T : ℤ) then 1 else 0 := by
  rw [dualRectSurfaceZ4_apply, (dir2ToPlaqZ4_dir_eq_dir01_iff I v).mpr hI]
  simp only [true_and]; rfl

/-- Explicit evaluation of `coboundary2Z4 (dualRectSurfaceZ4 R T)` on every `ℤ⁴` 3-cube. -/
theorem coboundary2Z4_dualRectSurfaceZ4 {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) (c : Dir 3 × SiteZ4) :
    coboundary2Z4 (dualRectSurfaceZ4 R T) c =
      if c.1 = dir3Compl 3 ∧ c.2 0 = 0 ∧ c.2 1 = 0 ∧ 0 ≤ c.2 3 ∧ c.2 3 < (T : ℤ) then
        (if c.2 2 = -1 then 1 else if c.2 2 = (R : ℤ) - 1 then -1 else 0)
      else if c.1 = dir3Compl 2 ∧ c.2 0 = 0 ∧ c.2 1 = 0 ∧ 0 ≤ c.2 2 ∧ c.2 2 < (R : ℤ) then
        (if c.2 3 = -1 then 1 else if c.2 3 = (T : ℤ) - 1 then -1 else 0)
      else 0 := by
  have hZeroTerm : ∀ (μ : Fin 4) (hμ : μ ∈ c.1.1),
      c.1.1.erase μ ≠ ({0, 1} : Finset (Fin 4)) →
      (orientSign μ c.1.1 : ℤ) *
        (dualRectSurfaceZ4 R T (dir2ToPlaqZ4 ⟨c.1.1.erase μ, card_erase_of_mem c.1.2 hμ⟩ (stepZ4 c.2 μ)) -
         dualRectSurfaceZ4 R T (dir2ToPlaqZ4 ⟨c.1.1.erase μ, card_erase_of_mem c.1.2 hμ⟩ c.2)) = 0 := by
    intro μ hμ hNe
    have h1 : (dir2ToPlaqZ4 ⟨c.1.1.erase μ, card_erase_of_mem c.1.2 hμ⟩ (stepZ4 c.2 μ)).1 ≠ dir01 :=
      fun h => hNe ((dir2ToPlaqZ4_dir_eq_dir01_iff _ _).mp h)
    have h2 : (dir2ToPlaqZ4 ⟨c.1.1.erase μ, card_erase_of_mem c.1.2 hμ⟩ c.2).1 ≠ dir01 :=
      fun h => hNe ((dir2ToPlaqZ4_dir_eq_dir01_iff _ _).mp h)
    rw [dualRectSurfaceZ4_apply, if_neg (fun hp => h1 hp.1),
      dualRectSurfaceZ4_apply, if_neg (fun hp => h2 hp.1), sub_self, mul_zero]
  obtain ⟨ν, hDir⟩ : ∃ ν : Fin 4, c.1 = dir3Compl ν :=
    ⟨dir3ComplEquiv.symm c.1, (dir3ComplEquiv.apply_symm_apply c.1).symm⟩
  have hν : (ν = 0 ∨ ν = 1) ∨ ν = 2 ∨ ν = 3 := by omega
  rcases hν with h01 | rfl | rfl
  · have hNe3 : c.1 ≠ dir3Compl 3 := by rcases h01 with rfl | rfl <;> (rw [hDir]; decide)
    have hNe2 : c.1 ≠ dir3Compl 2 := by rcases h01 with rfl | rfl <;> (rw [hDir]; decide)
    rw [if_neg (fun h => hNe3 h.1), if_neg (fun h => hNe2 h.1)]
    unfold coboundary2Z4; refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases hμ : μ ∈ c.1.1
    · rw [dif_pos hμ]; refine hZeroTerm μ hμ ?_
      have : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by omega
      rcases h01 with rfl | rfl <;> (rw [hDir]; rcases this with rfl | rfl | rfl | rfl <;> decide)
    · rw [dif_neg hμ]
  · have hNe3 : c.1 ≠ dir3Compl 3 := by rw [hDir]; decide
    rw [if_neg (fun h => hNe3 h.1)]; unfold coboundary2Z4
    have hMem3 : (3 : Fin 4) ∈ c.1.1 := by rw [hDir]; decide
    have hEr3 : (⟨c.1.1.erase 3, card_erase_of_mem c.1.2 hMem3⟩ : Dir 2).1 = {0, 1} := by
      dsimp only; rw [hDir]; decide
    rw [Finset.sum_eq_single (3 : Fin 4)
      (fun μ _ hne => by
        by_cases hμ : μ ∈ c.1.1
        · rw [dif_pos hμ]; refine hZeroTerm μ hμ ?_
          rw [hDir]; have : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide
        · rw [dif_neg hμ])
      (fun h => absurd (Finset.mem_univ _) h), dif_pos hMem3,
      show orientSign (3 : Fin 4) c.1.1 = 1 by rw [hDir]; decide, one_mul,
      dualRectSurfaceZ4_dir2ToPlaq hEr3, dualRectSurfaceZ4_dir2ToPlaq hEr3]
    simp only [stepZ4, Function.update_apply, Fin.reduceEq, ↓reduceIte]
    by_cases hBase : c.2 0 = 0 ∧ c.2 1 = 0 ∧ 0 ≤ c.2 2 ∧ c.2 2 < (R : ℤ)
    · conv_rhs => rw [if_pos ⟨hDir, hBase⟩]
      obtain ⟨h0, h1, h20, h2R⟩ := hBase
      simp only [h0, h1, h20, h2R, true_and]; split_ifs <;> omega
    · conv_rhs => rw [if_neg (fun h => hBase h.2)]
      rw [if_neg (fun h => hBase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩),
        if_neg (fun h => hBase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩), sub_self]
  · unfold coboundary2Z4
    have hMem2 : (2 : Fin 4) ∈ c.1.1 := by rw [hDir]; decide
    have hEr2 : (⟨c.1.1.erase 2, card_erase_of_mem c.1.2 hMem2⟩ : Dir 2).1 = {0, 1} := by
      dsimp only; rw [hDir]; decide
    rw [Finset.sum_eq_single (2 : Fin 4)
      (fun μ _ hne => by
        by_cases hμ : μ ∈ c.1.1
        · rw [dif_pos hμ]; refine hZeroTerm μ hμ ?_
          rw [hDir]; have : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide
        · rw [dif_neg hμ])
      (fun h => absurd (Finset.mem_univ _) h), dif_pos hMem2,
      show orientSign (2 : Fin 4) c.1.1 = 1 by rw [hDir]; decide, one_mul,
      dualRectSurfaceZ4_dir2ToPlaq hEr2, dualRectSurfaceZ4_dir2ToPlaq hEr2]
    simp only [stepZ4, Function.update_apply, Fin.reduceEq, ↓reduceIte]
    by_cases hBase : c.2 0 = 0 ∧ c.2 1 = 0 ∧ 0 ≤ c.2 3 ∧ c.2 3 < (T : ℤ)
    · conv_rhs => rw [if_pos ⟨hDir, hBase⟩]
      obtain ⟨h0, h1, h30, h3T⟩ := hBase
      simp only [h0, h1, h30, h3T, true_and, and_true]; split_ifs <;> omega
    · have hNe2 : c.1 ≠ dir3Compl 2 := by rw [hDir]; decide
      conv_rhs => rw [if_neg (fun h => hBase h.2), if_neg (fun h => hNe2 h.1)]
      rw [if_neg (fun h => hBase ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩),
        if_neg (fun h => hBase ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩), sub_self]

/-- Every cube in `coboundary2Z4Supp (dualRectSurfaceZ4 R T)` has unit charge `|d₂ Σ| = 1`. -/
theorem dualRectSurfaceZ4_unit_coboundary {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) :
    ∀ c ∈ coboundary2Z4Supp (dualRectSurfaceZ4 R T),
      |coboundary2Z4 (dualRectSurfaceZ4 R T) c| = 1 := by
  intro c hc
  have hne := (mem_coboundary2Z4Supp_iff (dualRectSurfaceZ4 R T) c).mp hc
  rw [coboundary2Z4_dualRectSurfaceZ4 hR hT c] at hne ⊢
  split_ifs at hne ⊢ <;> simp_all

/-- Exact structure of `coboundary2Z4Supp (dualRectSurfaceZ4 R T)`: 4 straight segments of lengths
`T, T, R, R`. -/
lemma mem_coboundary2Z4Supp_dualRectSurfaceZ4_iff {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T)
    (c : Dir 3 × SiteZ4) :
    c ∈ coboundary2Z4Supp (dualRectSurfaceZ4 R T) ↔
      (c.1 = dir3Compl 3 ∧ c.2 0 = 0 ∧ c.2 1 = 0 ∧
        (c.2 2 = -1 ∨ c.2 2 = (R : ℤ) - 1) ∧ 0 ≤ c.2 3 ∧ c.2 3 < (T : ℤ)) ∨
      (c.1 = dir3Compl 2 ∧ c.2 0 = 0 ∧ c.2 1 = 0 ∧
        0 ≤ c.2 2 ∧ c.2 2 < (R : ℤ) ∧ (c.2 3 = -1 ∨ c.2 3 = (T : ℤ) - 1)) := by
  rw [mem_coboundary2Z4Supp_iff, coboundary2Z4_dualRectSurfaceZ4 hR hT c]
  have hDirNe : dir3Compl (3 : Fin 4) ≠ dir3Compl (2 : Fin 4) := by decide
  constructor
  · intro hne; split_ifs at hne with h1 h2 h3 h4 h5 h6
    · exact Or.inl ⟨h1.1, h1.2.1, h1.2.2.1, Or.inl h2, h1.2.2.2.1, h1.2.2.2.2⟩
    · exact Or.inl ⟨h1.1, h1.2.1, h1.2.2.1, Or.inr h3, h1.2.2.2.1, h1.2.2.2.2⟩
    · exact absurd rfl hne
    · exact Or.inr ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2, Or.inl h5⟩
    · exact Or.inr ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2, Or.inr h6⟩
    · exact absurd rfl hne
    · exact absurd rfl hne
  · rintro (⟨hDir, h0, h1, h2, h30, h3T⟩ | ⟨hDir, h0, h1, h20, h2R, h3⟩)
    · rw [if_pos ⟨hDir, h0, h1, h30, h3T⟩]
      rcases h2 with h2 | h2
      · simp [h2]
      · rw [h2, if_neg (by omega), if_pos rfl]; decide
    · rw [if_neg (fun h => hDirNe (h.1.symm.trans hDir)), if_pos ⟨hDir, h0, h1, h20, h2R⟩]
      rcases h3 with h3 | h3
      · simp [h3]
      · rw [h3, if_neg (by omega), if_pos rfl]; decide

/-- Exact perimeter `(coboundary2Z4Supp (dualRectSurfaceZ4 R T)).card = 2 * (R + T)`. -/
theorem card_coboundary2Z4Supp_dualRectSurfaceZ4 {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) :
    (coboundary2Z4Supp (dualRectSurfaceZ4 R T)).card = 2 * (R + T) := by
  let s3m := (Finset.range T).image fun b : ℕ => (dir3Compl 3, dualRectSite (-1) (b : ℤ))
  let s3p := (Finset.range T).image fun b : ℕ => (dir3Compl 3, dualRectSite ((R : ℤ) - 1) (b : ℤ))
  let s2m := (Finset.range R).image fun a : ℕ => (dir3Compl 2, dualRectSite (a : ℤ) (-1))
  let s2p := (Finset.range R).image fun a : ℕ => (dir3Compl 2, dualRectSite (a : ℤ) ((T : ℤ) - 1))
  have hEq : coboundary2Z4Supp (dualRectSurfaceZ4 R T) = (s3m ∪ s3p) ∪ (s2m ∪ s2p) := by
    ext c; rw [mem_coboundary2Z4Supp_dualRectSurfaceZ4_iff hR hT]
    simp only [Finset.mem_union, Finset.mem_image, s3m, s3p, s2m, s2p, Finset.mem_range]
    constructor
    · rintro (⟨hDir, h0, h1, h2 | h2, h30, h3T⟩ | ⟨hDir, h0, h1, h20, h2R, h3 | h3⟩)
      · left; left; refine ⟨(c.2 3).toNat, by omega, Prod.ext hDir.symm (funext fun σ => ?_)⟩
        have : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> (simp [dualRectSite, h0, h1, h2]; try omega)
      · left; right; refine ⟨(c.2 3).toNat, by omega, Prod.ext hDir.symm (funext fun σ => ?_)⟩
        have : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> (simp [dualRectSite, h0, h1, h2]; try omega)
      · right; left; refine ⟨(c.2 2).toNat, by omega, Prod.ext hDir.symm (funext fun σ => ?_)⟩
        have : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> (simp [dualRectSite, h0, h1, h3]; try omega)
      · right; right; refine ⟨(c.2 2).toNat, by omega, Prod.ext hDir.symm (funext fun σ => ?_)⟩
        have : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> (simp [dualRectSite, h0, h1, h3]; try omega)
    · rintro ((⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) | (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩))
      · left; exact ⟨rfl, rfl, rfl, Or.inl rfl, by simp [dualRectSite], by simp [dualRectSite]; omega⟩
      · left; exact ⟨rfl, rfl, rfl, Or.inr rfl, by simp [dualRectSite], by simp [dualRectSite]; omega⟩
      · right; exact ⟨rfl, rfl, rfl, by simp [dualRectSite], by simp [dualRectSite]; omega, Or.inl rfl⟩
      · right; exact ⟨rfl, rfl, rfl, by simp [dualRectSite], by simp [dualRectSite]; omega, Or.inr rfl⟩
  have hDisj3 : Disjoint s3m s3p := Finset.disjoint_left.mpr fun c hc1 hc2 => by
    rcases Finset.mem_image.mp hc1 with ⟨b1, _, rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨b2, _, hEq'⟩
    have h2 := congrFun (congrArg Prod.snd hEq') (2 : Fin 4); simp [dualRectSite] at h2; omega
  have hDisj2 : Disjoint s2m s2p := Finset.disjoint_left.mpr fun c hc1 hc2 => by
    rcases Finset.mem_image.mp hc1 with ⟨a1, _, rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨a2, _, hEq'⟩
    have h3 := congrFun (congrArg Prod.snd hEq') (3 : Fin 4); simp [dualRectSite] at h3; omega
  have hDisj32 : Disjoint (s3m ∪ s3p) (s2m ∪ s2p) := Finset.disjoint_left.mpr fun c hc1 hc2 => by
    have hD1 : c.1 = dir3Compl 3 := by
      rcases Finset.mem_union.mp hc1 with h | h <;> (rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; rfl)
    have hD2 : c.1 = dir3Compl 2 := by
      rcases Finset.mem_union.mp hc2 with h | h <;> (rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; rfl)
    exact absurd (hD1.symm.trans hD2) (by decide)
  have hCard3 : s3m.card = T ∧ s3p.card = T :=
    ⟨by rw [Finset.card_image_of_injective _ (fun b₁ b₂ h => by
          have h3 := congrFun (congrArg Prod.snd h) (3 : Fin 4); simp [dualRectSite] at h3; exact h3), Finset.card_range],
     by rw [Finset.card_image_of_injective _ (fun b₁ b₂ h => by
          have h3 := congrFun (congrArg Prod.snd h) (3 : Fin 4); simp [dualRectSite] at h3; exact h3), Finset.card_range]⟩
  have hCard2 : s2m.card = R ∧ s2p.card = R :=
    ⟨by rw [Finset.card_image_of_injective _ (fun a₁ a₂ h => by
          have h2 := congrFun (congrArg Prod.snd h) (2 : Fin 4); simp [dualRectSite] at h2; exact h2), Finset.card_range],
     by rw [Finset.card_image_of_injective _ (fun a₁ a₂ h => by
          have h2 := congrFun (congrArg Prod.snd h) (2 : Fin 4); simp [dualRectSite] at h2; exact h2), Finset.card_range]⟩
  rw [hEq, Finset.card_union_of_disjoint hDisj32, Finset.card_union_of_disjoint hDisj3,
    Finset.card_union_of_disjoint hDisj2, hCard3.1, hCard3.2, hCard2.1, hCard2.2]; omega

lemma coboundary2Z4Supp_dualRectSurfaceZ4_nonempty {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) :
    (coboundary2Z4Supp (dualRectSurfaceZ4 R T)).Nonempty :=
  Finset.card_pos.mp (by rw [card_coboundary2Z4Supp_dualRectSurfaceZ4 hR hT]; omega)

end DualRectSurface

/-! ### 2. 1D Torus Line Sum and Uniform-in-`(N, R, T)` Rectangular Green's Bound -/

section UniformRectGreenBound

private lemma sum_tele_inv (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 2 (n + 1), ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
      1 - 1 / ((n + 1 : ℕ) : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have hIns : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIns, Finset.sum_insert (by simp), ih (by omega), show m + 2 - 1 = m + 1 by omega]; ring

private lemma sum_inv_nat_sq_add_one_le (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((k : ℝ) ^ 2 + 1) ≤ 3 / 2 := by
  cases m with
  | zero => simp; norm_num
  | succ n =>
    by_cases hn : n = 0
    · subst hn; norm_num
    · have hSplit : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hSplit, Finset.sum_insert (by simp)]
      have hTele : ∑ k ∈ Finset.Icc 2 (n + 1), (1 : ℝ) / ((k : ℝ) ^ 2 + 1) ≤
          ∑ k ∈ Finset.Icc 2 (n + 1), ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hkPos : (0 : ℝ) < (k : ℝ) := by linarith
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one,
          show (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) by
            have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hk1, hkPos.ne']; ring]
        refine one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
      have hSum := sum_tele_inv n (by omega)
      have hPos : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      have h1 : (1 : ℝ) / (((1 : ℕ) : ℝ) ^ 2 + 1) = 1 / 2 := by norm_num
      linarith

/-- **1D Torus Line Sum Bound:**
For every `M ≥ 1`, `z₀ : ZMod M`, and `s : Finset (ZMod M)`:
`∑ z ∈ s, 1 / ((torusDist1D M (z₀ - z) : ℝ)² + 1) ≤ 4`. -/
lemma sum_inv_sq_add_one_torus_le {M : ℕ} [NeZero M] (z₀ : ZMod M) (s : Finset (ZMod M)) :
    ∑ z ∈ s, (1 : ℝ) / ((torusDist1D M (z₀ - z) : ℝ) ^ 2 + 1) ≤ 4 := by
  calc ∑ z ∈ s, (1 : ℝ) / ((torusDist1D M (z₀ - z) : ℝ) ^ 2 + 1)
      ≤ ∑ z : ZMod M, (1 : ℝ) / ((torusDist1D M (z₀ - z) : ℝ) ^ 2 + 1) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    _ = ∑ u : ZMod M, (1 : ℝ) / ((torusDist1D M u : ℝ) ^ 2 + 1) :=
        Fintype.sum_equiv (Equiv.subLeft z₀) _ _ fun _ => rfl
    _ = (1 : ℝ) / ((torusDist1D M 0 : ℝ) ^ 2 + 1) +
        ∑ u ∈ (Finset.univ : Finset (ZMod M)).erase 0, (1 : ℝ) / ((torusDist1D M u : ℝ) ^ 2 + 1) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod M))).symm
    _ ≤ 1 + 3 / 2 + 3 / 2 := by
        have h0 : (1 : ℝ) / ((torusDist1D M 0 : ℝ) ^ 2 + 1) = 1 := by simp [torusDist1D]
        rw [h0]
        let sLo := ((Finset.univ : Finset (ZMod M)).erase 0).filter fun u => u.val ≤ M / 2
        let sHi := ((Finset.univ : Finset (ZMod M)).erase 0).filter fun u => ¬u.val ≤ M / 2
        have hSplit : ∑ u ∈ (Finset.univ : Finset (ZMod M)).erase 0,
              (1 : ℝ) / ((torusDist1D M u : ℝ) ^ 2 + 1) =
            (∑ u ∈ sLo, (1 : ℝ) / ((torusDist1D M u : ℝ) ^ 2 + 1)) +
            (∑ u ∈ sHi, (1 : ℝ) / ((torusDist1D M u : ℝ) ^ 2 + 1)) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        have hLo : ∑ u ∈ sLo, (1 : ℝ) / ((torusDist1D M u : ℝ) ^ 2 + 1) ≤ 3 / 2 := by
          have hSub : sLo.image ZMod.val ⊆ Finset.Icc 1 (M / 2) := fun k hk => by
            rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
            have hne : u ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_filter.mp hu).1
            have hPos : 0 < u.val := Nat.pos_of_ne_zero fun h0 => hne (by
              have := ZMod.natCast_zmod_val u; rw [h0, Nat.cast_zero] at this; exact this.symm)
            exact Finset.mem_Icc.mpr ⟨hPos, (Finset.mem_filter.mp hu).2⟩
          have hSumEq : ∑ u ∈ sLo, (1 : ℝ) / ((torusDist1D M u : ℝ) ^ 2 + 1) =
              ∑ k ∈ sLo.image ZMod.val, (1 : ℝ) / ((k : ℝ) ^ 2 + 1) := by
            rw [Finset.sum_image (fun u₁ _ u₂ _ h => ZMod.val_injective M h)]
            refine Finset.sum_congr rfl fun u hu => ?_
            have hle : u.val ≤ M / 2 := (Finset.mem_filter.mp hu).2
            rw [show torusDist1D M u = u.val by unfold torusDist1D; omega]
          rw [hSumEq]
          exact (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity).trans
            (sum_inv_nat_sq_add_one_le (M / 2))
        have hHi : ∑ u ∈ sHi, (1 : ℝ) / ((torusDist1D M u : ℝ) ^ 2 + 1) ≤ 3 / 2 := by
          let fHi : ZMod M → ℕ := fun u => M - u.val
          have hInj : Set.InjOn fHi sHi := fun u₁ _ u₂ _ h => by
            have h1 := u₁.val_lt; have h2 := u₂.val_lt
            exact ZMod.val_injective M (by dsimp only [fHi] at h; omega)
          have hSub : sHi.image fHi ⊆ Finset.Icc 1 (M / 2) := fun k hk => by
            rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
            have hGt : ¬u.val ≤ M / 2 := (Finset.mem_filter.mp hu).2
            have hLt : u.val < M := u.val_lt
            exact Finset.mem_Icc.mpr ⟨by dsimp [fHi]; omega, by dsimp [fHi]; omega⟩
          have hSumEq : ∑ u ∈ sHi, (1 : ℝ) / ((torusDist1D M u : ℝ) ^ 2 + 1) =
              ∑ k ∈ sHi.image fHi, (1 : ℝ) / ((k : ℝ) ^ 2 + 1) := by
            rw [Finset.sum_image hInj]
            refine Finset.sum_congr rfl fun u hu => ?_
            have hGt : ¬u.val ≤ M / 2 := (Finset.mem_filter.mp hu).2
            have hLt : u.val < M := u.val_lt
            rw [show torusDist1D M u = M - u.val by unfold torusDist1D; omega]
          rw [hSumEq]
          exact (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity).trans
            (sum_inv_nat_sq_add_one_le (M / 2))
        linarith
    _ = 4 := by norm_num

/-- Universal `(N, R, T)`-independent Green's function `ℓ^∞` constant for arbitrary rectangular
dual loops: `16 * 2 * 1806 * 4 = 231168`. -/
def rectGreenConst : ℝ := 231168

lemma rectGreenConst_pos : 0 < rectGreenConst := by unfold rectGreenConst; norm_num

/-- **Universal `(N, R, T)`-Independent `ℓ^∞` Bound on `op3Inv` for Arbitrary-Size Dual Rectangles:**
For EVERY `R ≥ 1`, `T ≥ 1`, `lo : SiteZ4`, `N ≥ 2`, and EVERY `c : BoxCell (isoL N) 3`:
`|(op3Inv (isoL N) (bd2ToW3 (isoL N) (intToReal2 (restrictSurfaceToBox lo (isoL N) (dualRectSurfaceZ4 R T))))).1.ofLp c| ≤ rectGreenConst`,
with `rectGreenConst = 231168` strictly independent of `N`, `R`, and `T`. -/
theorem abs_op3Inv_dualRectSurface_le_const {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T)
    (lo : SiteZ4) {N : ℕ} [NeZero N] (hN : 2 ≤ N) (c : BoxCell (isoL N) 3) :
    |(op3Inv (isoL N) (bd2ToW3 (isoL N)
        (intToReal2 (restrictSurfaceToBox lo (isoL N) (dualRectSurfaceZ4 R T))))).1.ofLp c| ≤
      rectGreenConst := by
  have : NeZero (2 * N) := ⟨by omega⟩
  set S := dualRectSurfaceZ4 R T
  set f : BCochain ℝ (isoL N) 2 := intToReal2 (restrictSurfaceToBox lo (isoL N) S)
  let emb3 (c' : BoxCell (isoL N) 3) : Dir 3 × SiteZ4 := (c'.1.1, fun σ => lo σ + (c'.1.2 σ).val)
  have hBdVal : ∀ c' : BoxCell (isoL N) 3, bd ℝ (isoL N) 2 f c' = (coboundary2Z4 S (emb3 c') : ℝ) := fun c' => by
    simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, coboundary2Z4, Int.cast_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases hμ : μ ∈ c'.1.1.1
    · rw [dif_pos hμ, dif_pos hμ]; push_cast
      have hP : embedBoxCell2 lo (boxFacePlus c' μ hμ) =
          dir2ToPlaqZ4 ⟨c'.1.1.1.erase μ, card_erase_of_mem c'.1.1.2 hμ⟩ (stepZ4 (emb3 c').2 μ) :=
        Prod.ext rfl (funext fun σ => by
          by_cases hσ : σ = μ
          · subst hσ; simp [embedBoxCell2, boxFacePlus, boxStep, dir2ToPlaqZ4, stepZ4, emb3]; omega
          · simp [embedBoxCell2, boxFacePlus, boxStep, dir2ToPlaqZ4, stepZ4, emb3, hσ])
      have hM : embedBoxCell2 lo (boxFaceMinus c' μ hμ) =
          dir2ToPlaqZ4 ⟨c'.1.1.1.erase μ, card_erase_of_mem c'.1.1.2 hμ⟩ (emb3 c').2 := rfl
      simp only [f, intToReal2, restrictSurfaceToBox, hP, hM]; ring
    · rw [dif_neg hμ, dif_neg hμ, Int.cast_zero]
  refine (abs_op3Inv_bd2_le_sum_torusGreen4D hN f c).trans ?_
  have hEachG : ∀ g : Fin 4 → Bool,
      ∑ c' ∈ (suppBd2 (isoL N) f).filter (fun c' => c'.1.1 = c.1.1),
        |torusGreen4D (2 * N) ((embBoxCell N c).2 - (reflectCell N g (embBoxCell N c')).2)| *
          |bd ℝ (isoL N) 2 f c'| ≤ 2 * (1806 * 4) := fun g => by
    set Sg := (suppBd2 (isoL N) f).filter (fun c' => c'.1.1 = c.1.1)
    have hUnit : ∀ c' ∈ Sg, |bd ℝ (isoL N) 2 f c'| = 1 := fun c' hc' => by
      have hne : bd ℝ (isoL N) 2 f c' ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hc').1).2
      rw [hBdVal c'] at hne ⊢
      have hMem : emb3 c' ∈ coboundary2Z4Supp S :=
        (mem_coboundary2Z4Supp_iff S (emb3 c')).mpr (by exact_mod_cast hne)
      exact_mod_cast dualRectSurfaceZ4_unit_coboundary hR hT (emb3 c') hMem
    have hLineBound : ∀ (μ : Fin 4) (s : Finset (BoxCell (isoL N) 3)),
        s ⊆ Sg →
        (∀ c₁ ∈ s, ∀ c₂ ∈ s, ∀ ρ : Fin 4, ρ ≠ μ → (c₁.1.2 ρ).val = (c₂.1.2 ρ).val) →
        ∑ c' ∈ s, |torusGreen4D (2 * N) ((embBoxCell N c).2 - (reflectCell N g (embBoxCell N c')).2)| *
          |bd ℝ (isoL N) 2 f c'| ≤ 1806 * 4 := fun μ s hsSub hConst => by
      let proj (c' : BoxCell (isoL N) 3) : ZMod (2 * N) := (reflectCell N g (embBoxCell N c')).2 μ
      have hInj : Set.InjOn proj s := fun c₁ hc₁ c₂ hc₂ hEq => by
        have hd1 : c₁.1.1 = c.1.1 := (Finset.mem_filter.mp (hsSub hc₁)).2
        have hd2 : c₂.1.1 = c.1.1 := (Finset.mem_filter.mp (hsSub hc₂)).2
        have hCell : reflectCell N g (embBoxCell N c₁) = reflectCell N g (embBoxCell N c₂) := by
          refine Prod.ext (by change c₁.1.1 = c₂.1.1; rw [hd1, hd2]) (funext fun ρ => ?_)
          by_cases hρ : ρ = μ
          · subst hρ; exact hEq
          · have hCoord : (c₁.1.2 ρ).val = (c₂.1.2 ρ).val := hConst c₁ hc₁ c₂ hc₂ ρ hρ
            have hDir : c₁.1.1 = c₂.1.1 := hd1.trans hd2.symm
            dsimp only [reflectCell, embBoxCell]; rw [hDir, hCoord]
        exact (reflectCell_embBoxCell_inj N hN hCell).2
      calc ∑ c' ∈ s, |torusGreen4D (2 * N) ((embBoxCell N c).2 - (reflectCell N g (embBoxCell N c')).2)| *
              |bd ℝ (isoL N) 2 f c'|
          ≤ ∑ c' ∈ s, 1806 * ((1 : ℝ) / ((torusDist1D (2 * N) ((embBoxCell N c).2 μ - proj c') : ℝ) ^ 2 + 1)) := by
            refine Finset.sum_le_sum fun c' hc' => ?_
            rw [hUnit c' (hsSub hc'), mul_one]
            refine (abs_torusGreen4D_le (2 * N) (by omega) _).trans ?_
            rw [mul_one_div]
            have hDist : (torusDist1D (2 * N) ((embBoxCell N c).2 μ - proj c') : ℝ) ≤
                (torusLinfDist (2 * N) ((embBoxCell N c).2 - (reflectCell N g (embBoxCell N c')).2) : ℝ) :=
              Nat.cast_le.mpr (torusDist1D_le_torusLinfDist (2 * N)
                ((embBoxCell N c).2 - (reflectCell N g (embBoxCell N c')).2) μ)
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            nlinarith [Nat.cast_nonneg (α := ℝ) (torusDist1D (2 * N) ((embBoxCell N c).2 μ - proj c'))]
        _ = 1806 * ∑ z ∈ s.image proj, (1 : ℝ) / ((torusDist1D (2 * N) ((embBoxCell N c).2 μ - z) : ℝ) ^ 2 + 1) := by
            rw [← Finset.mul_sum, Finset.sum_image hInj]
        _ ≤ 1806 * 4 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_add_one_torus_le _ _) (by norm_num)
    have hMemStruct : ∀ c' ∈ Sg,
        (c.1.1 = dir3Compl 3 ∧ lo 0 + (c'.1.2 0).val = 0 ∧ lo 1 + (c'.1.2 1).val = 0 ∧
          (lo 2 + (c'.1.2 2).val = -1 ∨ lo 2 + (c'.1.2 2).val = (R : ℤ) - 1)) ∨
        (c.1.1 = dir3Compl 2 ∧ lo 0 + (c'.1.2 0).val = 0 ∧ lo 1 + (c'.1.2 1).val = 0 ∧
          (lo 3 + (c'.1.2 3).val = -1 ∨ lo 3 + (c'.1.2 3).val = (T : ℤ) - 1)) := fun c' hc' => by
      have hne : bd ℝ (isoL N) 2 f c' ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hc').1).2
      have hd : c'.1.1 = c.1.1 := (Finset.mem_filter.mp hc').2
      rw [hBdVal c'] at hne
      have hMem := (mem_coboundary2Z4Supp_dualRectSurfaceZ4_iff hR hT (emb3 c')).mp
        ((mem_coboundary2Z4Supp_iff S (emb3 c')).mpr (by exact_mod_cast hne))
      rcases hMem with h3 | h2
      · left; exact ⟨hd.symm.trans h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1⟩
      · right; exact ⟨hd.symm.trans h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.2.2⟩
    by_cases hD3 : c.1.1 = dir3Compl 3
    · rw [← Finset.sum_filter_add_sum_filter_not Sg (fun c' => lo 2 + (c'.1.2 2).val = -1)]
      have hB1 := hLineBound 3 (Sg.filter fun c' => lo 2 + (c'.1.2 2).val = -1) (Finset.filter_subset _ _)
        fun c₁ hc₁ c₂ hc₂ ρ hρ => by
          have h1 := (hMemStruct c₁ (Finset.mem_filter.mp hc₁).1).resolve_right (fun h => absurd (hD3.symm.trans h.1) (by decide))
          have h2 := (hMemStruct c₂ (Finset.mem_filter.mp hc₂).1).resolve_right (fun h => absurd (hD3.symm.trans h.1) (by decide))
          have hm1 := (Finset.mem_filter.mp hc₁).2; have hm2 := (Finset.mem_filter.mp hc₂).2
          have : ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hρ | omega
      have hB2 := hLineBound 3 (Sg.filter fun c' => ¬lo 2 + (c'.1.2 2).val = -1) (Finset.filter_subset _ _)
        fun c₁ hc₁ c₂ hc₂ ρ hρ => by
          have h1 := (hMemStruct c₁ (Finset.mem_filter.mp hc₁).1).resolve_right (fun h => absurd (hD3.symm.trans h.1) (by decide))
          have h2 := (hMemStruct c₂ (Finset.mem_filter.mp hc₂).1).resolve_right (fun h => absurd (hD3.symm.trans h.1) (by decide))
          have hp1 := h1.2.2.2.resolve_left (Finset.mem_filter.mp hc₁).2
          have hp2 := h2.2.2.2.resolve_left (Finset.mem_filter.mp hc₂).2
          have : ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hρ | omega
      linarith
    · by_cases hD2 : c.1.1 = dir3Compl 2
      · rw [← Finset.sum_filter_add_sum_filter_not Sg (fun c' => lo 3 + (c'.1.2 3).val = -1)]
        have hB1 := hLineBound 2 (Sg.filter fun c' => lo 3 + (c'.1.2 3).val = -1) (Finset.filter_subset _ _)
          fun c₁ hc₁ c₂ hc₂ ρ hρ => by
            have h1 := (hMemStruct c₁ (Finset.mem_filter.mp hc₁).1).resolve_left (fun h => hD3 h.1)
            have h2 := (hMemStruct c₂ (Finset.mem_filter.mp hc₂).1).resolve_left (fun h => hD3 h.1)
            have hm1 := (Finset.mem_filter.mp hc₁).2; have hm2 := (Finset.mem_filter.mp hc₂).2
            have : ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hρ | omega
        have hB2 := hLineBound 2 (Sg.filter fun c' => ¬lo 3 + (c'.1.2 3).val = -1) (Finset.filter_subset _ _)
          fun c₁ hc₁ c₂ hc₂ ρ hρ => by
            have h1 := (hMemStruct c₁ (Finset.mem_filter.mp hc₁).1).resolve_left (fun h => hD3 h.1)
            have h2 := (hMemStruct c₂ (Finset.mem_filter.mp hc₂).1).resolve_left (fun h => hD3 h.1)
            have hp1 := h1.2.2.2.resolve_left (Finset.mem_filter.mp hc₁).2
            have hp2 := h2.2.2.2.resolve_left (Finset.mem_filter.mp hc₂).2
            have : ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hρ | omega
        linarith
      · rw [Finset.eq_empty_iff_forall_notMem.mpr fun c' hc' =>
          (hMemStruct c' hc').elim (fun h => hD3 h.1) (fun h => hD2 h.1), Finset.sum_empty]; norm_num
  refine (Finset.sum_le_sum fun g _ => hEachG g).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, rectGreenConst]; norm_num

end UniformRectGreenBound

end
end SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop
