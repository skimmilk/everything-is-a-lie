/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap.LinkDistanceGeometry
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.U1BulkState
import SymmetryPhysics.LatticeGauge.U1Coulomb.LatticeAnimal
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# 4D Compact `U(1)` Villain Plaquette Perturbation, Cell Bijections & `ppExpect` Bridge

Bridges the 4D compact `U(1)` Villain free-boundary box model (`Box4DVillainModel`, `U1BulkState`)
to the general plaquette-perturbation polymer engine (`PlaquettePerturbExpansion` /
`PlaquettePerturbDecay`):

1. **Explicit Coupling Window & Witness (`U1VillainGapWindow`, `u1VillainGapWindow_witness`):**
   `U1VillainGapWindow β := 0 < β ∧ β ≤ 1 / 4 ∧ 84 * (2 ^ 20 * e ^ 3 * (4 * e ^ (-(1 / (2β))))) ≤ 1`,
   inhabited by the explicit rational witness `β = 1 / 100`.
2. **Poisson-Fourier Perturbation Bound (`abs_villainPlaqPerturb_le`):**
   `|villainWeightU1 β θ / √(1 / (2π β)) - 1| ≤ 4 * exp(-(1 / (2β)))` for all `0 < β ≤ 1 / 4`.
3. **Exact Cubical-Box Cell Bijections (`boxCell1EquivLink4D`, `plaq4DEquivBoxCell2`,
   `boxFace_mem_plaq4DEdges`):** Identifies `BoxCell (L + 1) 1 ≃ Link4D L` and
   `Z2D4.Plaq4D L ≃ BoxCell (L + 1) 2` while preserving ambient embeddings and plaquette locality.
4. **Exact Real/Imaginary Expectation Identification (`boxVillainWilsonExpect_re_im_eq_ppExpect`):**
   Expresses `(boxVillainWilsonExpect (L + 1) β 1 J).re` as `ppExpect u1HaarMeasure (u1PlaqPerturb4D β)`
   of the real part of `boxWilsonLoop`, with vanishing imaginary-part expectation.
-/

namespace SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap

open scoped Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.WegnerDuality4D SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1D4SpinWave SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Coulomb SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-! ### 1. Explicit Small-`β` Coupling Window, Concrete Witness & Poisson Perturbation Bound -/

/-- Explicit small-`β` coupling window for the 4D compact `U(1)` Villain spectral mass gap (`m = 1`). -/
def U1VillainGapWindow (β : ℝ) : Prop :=
  0 < β ∧ β ≤ 1 / 4 ∧ 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (4 * Real.exp (-(1 / (2 * β))))) ≤ 1

/-- Explicit concrete rational coupling witness `β = 1 / 100` inside `U1VillainGapWindow`. -/
theorem u1VillainGapWindow_witness : U1VillainGapWindow (1 / 100) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hExp : Real.exp 3 * Real.exp (-(1 / (2 * (1 / 100 : ℝ)))) = Real.exp (-47) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have h2ltE : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (by linarith [Real.exp_one_gt_d9])
  have h2pow : (2 : ℝ) ^ 29 ≤ Real.exp 47 := by
    calc (2 : ℝ) ^ 29 ≤ (Real.exp 1) ^ 29 := pow_le_pow_left₀ (by norm_num) h2ltE 29
      _ = Real.exp ((29 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 29).symm
      _ ≤ Real.exp 47 := Real.exp_le_exp.mpr (by norm_num)
  have hCoeff : 84 * (2 : ℝ) ^ 20 * 4 ≤ (2 : ℝ) ^ 29 := by norm_num
  calc 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (4 * Real.exp (-(1 / (2 * (1 / 100 : ℝ))))))
      = (84 * (2 : ℝ) ^ 20 * 4) * (Real.exp 3 * Real.exp (-(1 / (2 * (1 / 100 : ℝ))))) := by ring
    _ = (84 * (2 : ℝ) ^ 20 * 4) * Real.exp (-47) := by rw [hExp]
    _ ≤ Real.exp 47 * Real.exp (-47) :=
        mul_le_mul_of_nonneg_right (hCoeff.trans h2pow) (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Normalized Villain plaquette perturbation `v_β(θ) / √(1 / (2π β)) - 1`. -/
def villainPlaqPerturb (β : ℝ) (θ : U1) : ℝ :=
  villainWeightU1 β θ / Real.sqrt (1 / (2 * Real.pi * β)) - 1

lemma continuous_villainPlaqPerturb {β : ℝ} (hβ : 0 < β) : Continuous (villainPlaqPerturb β) :=
  ((continuous_villainWeightU1 hβ).div_const _).sub continuous_const

/-- Uniform Poisson-Fourier small-`β` perturbation bound:
`|villainPlaqPerturb β θ| ≤ 4 * exp(-(1 / (2β)))` for every `0 < β ≤ 1 / 4` and `θ : U1`. -/
theorem abs_villainPlaqPerturb_le {β : ℝ} (hβ : 0 < β) (hβ4 : β ≤ 1 / 4) (θ : U1) :
    |villainPlaqPerturb β θ| ≤ 4 * Real.exp (-(1 / (2 * β))) := by
  set s : ℝ := Real.sqrt (1 / (2 * Real.pi * β))
  have hsPos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let g : ℤ → ℂ := fun m => (Real.exp (-((m : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char m θ
  have hgNorm : ∀ m : ℤ, ‖g m‖ = Real.exp (-((m : ℝ) ^ 2 / (2 * β))) := fun m => by
    dsimp only [g]
    rw [norm_mul, norm_u1Char, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hgSumNorm : Summable (fun m : ℤ => ‖g m‖) := (summable_exp_neg_sq_div hβ).congr fun m => (hgNorm m).symm
  have hgSum : Summable g := hgSumNorm.of_norm
  let g0Fun : ℤ → ℂ := fun m => if m = 0 then g 0 else 0
  let gNeFun : ℤ → ℂ := fun m => if m = 0 then 0 else g m
  have hgSplitFun : g = fun m => g0Fun m + gNeFun m := funext fun m => by
    by_cases h : m = 0
    · subst h; simp only [g0Fun, gNeFun, ↓reduceIte, add_zero]
    · simp only [g0Fun, gNeFun, h, ↓reduceIte, zero_add]
  have hSum0 : Summable g0Fun := summable_of_ne_finset_zero (s := {0}) fun m hm => by
    have hne : m ≠ 0 := Finset.mem_singleton.not.mp hm
    simp only [g0Fun, hne, ↓reduceIte]
  have hSumNeNorm : Summable (fun m : ℤ => ‖gNeFun m‖) :=
    hgSumNorm.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
      by_cases h : m = 0
      · simp only [gNeFun, h, ↓reduceIte, norm_zero, norm_nonneg]
      · simp only [gNeFun, h, ↓reduceIte, le_rfl]
  have hSumNe : Summable gNeFun := hSumNeNorm.of_norm
  have hTsum0 : ∑' m : ℤ, g0Fun m = g 0 := tsum_ite_eq (0 : ℤ) (fun _ => g 0)
  have hSplit : ∑' m : ℤ, g m = g 0 + ∑' m : ℤ, gNeFun m := by
    conv_lhs => rw [hgSplitFun]
    rw [hSum0.tsum_add hSumNe, hTsum0]
  have hg0 : g 0 = 1 := by
    dsimp only [g]; rw [u1Char_zero_charge, mul_one]; simp
  have hPertC : ((villainPlaqPerturb β θ : ℝ) : ℂ) = ∑' m : ℤ, gNeFun m := by
    have hPois := villainWeightU1_poisson_expansion hβ θ
    change (villainWeightU1 β θ : ℂ) = (s : ℂ) * ∑' m : ℤ, g m at hPois
    rw [hSplit, hg0] at hPois
    unfold villainPlaqPerturb
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, hPois,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hsPos.ne'), add_sub_cancel_left]
  have hTsumSub : ∑' m : ℤ, ‖gNeFun m‖ =
      ∑' r : { m : ℤ // m ≠ 0 }, Real.exp (-((1 / (2 * β)) * (r.1 : ℝ) ^ 2)) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun r => r.1.1)
      (fun _ _ h => Subtype.ext (Subtype.ext h)) ?_ ?_
    · intro m hm
      have hm0 : m ≠ 0 := fun h0 => hm (by simp only [gNeFun, h0, ↓reduceIte, norm_zero])
      exact ⟨⟨⟨m, hm0⟩, (Real.exp_pos _).ne'⟩, rfl⟩
    · intro r
      simp only [gNeFun, r.1.2, ↓reduceIte]
      rw [hgNorm r.1.1]; congr 1; ring
  have hcGe2 : (2 : ℝ) ≤ 1 / (2 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
  calc |villainPlaqPerturb β θ|
      = ‖((villainPlaqPerturb β θ : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑' m : ℤ, gNeFun m‖ := by rw [hPertC]
    _ ≤ ∑' m : ℤ, ‖gNeFun m‖ := norm_tsum_le_tsum_norm hSumNeNorm
    _ = ∑' r : { m : ℤ // m ≠ 0 }, Real.exp (-((1 / (2 * β)) * (r.1 : ℝ) ^ 2)) := hTsumSub
    _ ≤ 4 * Real.exp (-(1 / (2 * β))) := tsum_exp_neg_mul_sq_ne_zero_le hcGe2

/-! ### 2. Exact Cell Bijections `BoxCell (L + 1) ≃ Link4D L / Plaq4D L` & `ppExpect` Bridge -/

section U1BoxBridge

private lemma link4D_eq_of_eq {L : Fin 4 → ℕ} {e₁ e₂ : Link4D L}
    (h1 : e₁.1 = e₂.1) (h2 : e₁.2.1 = e₂.2.1) : e₁ = e₂ := by
  rcases e₁ with ⟨μ₁, ⟨v₁, hv₁⟩⟩; rcases e₂ with ⟨μ₂, ⟨v₂, hv₂⟩⟩
  dsimp only at h1 h2; subst h1; subst h2; rfl

private lemma plaq4D_eq_of_eq {L : Fin 4 → ℕ} {p₁ p₂ : Z2D4.Plaq4D L}
    (h1 : p₁.1 = p₂.1) (h2 : p₁.2.1 = p₂.2.1) (h3 : p₁.2.2.1 = p₂.2.2.1) : p₁ = p₂ := by
  rcases p₁ with ⟨μ₁, ν₁, ⟨v₁, h₁⟩⟩; rcases p₂ with ⟨μ₂, ν₂, ⟨v₂, h₂⟩⟩
  dsimp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl

/-- Exact bijection between 1-cells of the cubical box `Λ_{L + 1}` and `Link4D L`. -/
def boxCell1EquivLink4D (L : Fin 4 → ℕ) : BoxCell (fun μ => L μ + 1) 1 ≃ Link4D L where
  toFun c := ⟨dir1Equiv.symm c.1.1, ⟨c.1.2,
    Nat.lt_of_succ_lt_succ (c.2 (dir1Equiv.symm c.1.1) (dir1Equiv_symm_mem c.1.1))⟩⟩
  invFun e := ⟨(dir1Equiv e.1, e.2.1), fun μ hμ => by
    have hEq : μ = e.1 := Finset.mem_singleton.mp hμ
    subst hEq; exact Nat.succ_lt_succ e.2.2⟩
  left_inv c := boxCell_ext (congrArg Subtype.val (dir1Equiv.apply_symm_apply c.1.1)) fun _ => rfl
  right_inv e := link4D_eq_of_eq (dir1Equiv.symm_apply_apply e.1) rfl

lemma embedBoxCell1_eq_shiftedEmbedLink4D (lo : SiteZ4) (L : Fin 4 → ℕ)
    (c : BoxCell (fun μ => L μ + 1) 1) :
    embedBoxCell1 lo c = shiftedEmbedLink4D lo (boxCell1EquivLink4D L c) := by
  refine Prod.ext rfl (funext fun ρ => ?_)
  simp [embedBoxCell1, shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D, boxCell1EquivLink4D, add_comm]

/-- Exact bijection between `Z2D4.Plaq4D L` and 2-cells of `Λ_{L + 1}`. -/
def plaq4DEquivBoxCell2 (L : Fin 4 → ℕ) : Z2D4.Plaq4D L ≃ BoxCell (fun μ => L μ + 1) 2 where
  toFun p :=
    ⟨(⟨{p.1, p.2.1}, Finset.card_pair (ne_of_lt p.2.2.2.1)⟩, p.2.2.1), fun ρ hρ => by
      rcases Finset.mem_insert.mp hρ with rfl | h'
      · exact Nat.succ_lt_succ p.2.2.2.2.1
      · rw [Finset.mem_singleton.mp h']; exact Nat.succ_lt_succ p.2.2.2.2.2⟩
  invFun c :=
    let hNe : c.1.1.1.Nonempty := Finset.card_pos.mp (by rw [c.1.1.2]; omega)
    let μ := c.1.1.1.min' hNe
    let ν := c.1.1.1.max' hNe
    have hlt : μ < ν := lt_of_le_of_ne (Finset.min'_le _ _ (Finset.max'_mem _ hNe)) fun hEq => by
      have hSub : c.1.1.1 ⊆ {μ} := fun x hx => Finset.mem_singleton.mpr
        (le_antisymm ((Finset.le_max' _ x hx).trans_eq hEq.symm) (Finset.min'_le _ x hx))
      have hCard : c.1.1.1.card ≤ 1 := (Finset.card_le_card hSub).trans (by simp)
      have := c.1.1.2; omega
    ⟨μ, ν, ⟨c.1.2, hlt,
      Nat.lt_of_succ_lt_succ (c.2 μ (Finset.min'_mem _ hNe)),
      Nat.lt_of_succ_lt_succ (c.2 ν (Finset.max'_mem _ hNe))⟩⟩
  left_inv p := by
    rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
    have hMin : ({μ, ν} : Finset (Fin 4)).min' (Finset.insert_nonempty _ _) = μ :=
      le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
        (Finset.le_min' _ _ _ fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'; exact le_rfl; exact (Finset.mem_singleton.mp hx' ▸ hlt.le))
    have hMax : ({μ, ν} : Finset (Fin 4)).max' (Finset.insert_nonempty _ _) = ν :=
      le_antisymm (Finset.max'_le _ _ _ fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'; exact hlt.le; exact (Finset.mem_singleton.mp hx' ▸ le_rfl))
        (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact plaq4D_eq_of_eq hMin hMax rfl
  right_inv c := by
    have hNe : c.1.1.1.Nonempty := Finset.card_pos.mp (by rw [c.1.1.2]; omega)
    let μ := c.1.1.1.min' hNe; let ν := c.1.1.1.max' hNe
    have hne : μ ≠ ν := fun hEq => by
      have hSub : c.1.1.1 ⊆ {μ} := fun x hx => Finset.mem_singleton.mpr
        (le_antisymm ((Finset.le_max' _ x hx).trans_eq hEq.symm) (Finset.min'_le _ x hx))
      have hCard : c.1.1.1.card ≤ 1 := (Finset.card_le_card hSub).trans (by simp)
      have := c.1.1.2; omega
    have hSet : ({μ, ν} : Finset (Fin 4)) = c.1.1.1 :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.min'_mem _ hNe
          · rw [Finset.mem_singleton.mp hx']; exact Finset.max'_mem _ hNe)
        (by rw [c.1.1.2, Finset.card_pair hne])
    exact boxCell_ext hSet fun _ => rfl

private lemma plaq4DEdges_mk' {L : Fin 4 → ℕ} {μ ν : Fin 4} {v : Site4D L} {hlt : μ < ν}
    {hμ : (v μ).1 < L μ} {hν : (v ν).1 < L ν} :
    plaq4DEdges (⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ : Z2D4.Plaq4D L) =
      {⟨μ, ⟨v, hμ⟩⟩, ⟨ν, ⟨stepSite v μ hμ, by simpa [stepSite, ne_of_gt hlt] using hν⟩⟩,
       ⟨μ, ⟨stepSite v ν hν, by simpa [stepSite, ne_of_lt hlt] using hμ⟩⟩, ⟨ν, ⟨v, hν⟩⟩} := rfl

lemma boxFace_mem_plaq4DEdges {L : Fin 4 → ℕ} (p : Z2D4.Plaq4D L) (ρ : Fin 4)
    (hρ : ρ ∈ (plaq4DEquivBoxCell2 L p).1.1.1) :
    boxCell1EquivLink4D L (boxFaceMinus (plaq4DEquivBoxCell2 L p) ρ hρ) ∈ plaq4DEdges p ∧
    boxCell1EquivLink4D L (boxFacePlus (plaq4DEquivBoxCell2 L p) ρ hρ) ∈ plaq4DEdges p := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  have hne : μ ≠ ν := ne_of_lt hlt
  have hρ' : ρ = μ ∨ ρ = ν := by simpa [plaq4DEquivBoxCell2] using hρ
  rw [plaq4DEdges_mk' (hlt := hlt) (hμ := hμ) (hν := hν)]
  have hDirEq : ∀ {a : Fin 4} {d : Dir 1}, d.1 = {a} → dir1Equiv.symm d = a := fun {a} {d} h => by
    have hd : d = dir1Equiv a := Subtype.ext h
    rw [hd, dir1Equiv.symm_apply_apply]
  rcases hρ' with rfl | rfl
  · have hEr : ({ρ, ν} : Finset (Fin 4)).erase ρ = {ν} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, h⟩ => h.resolve_left hx, fun hx => ⟨hx ▸ hne.symm, Or.inr hx⟩⟩
    have hD1 : dir1Equiv.symm (boxFaceMinus (plaq4DEquivBoxCell2 L ⟨ρ, ν, ⟨v, hlt, hμ, hν⟩⟩) ρ hρ).1.1 = ν :=
      hDirEq hEr
    have hD2 : dir1Equiv.symm (boxFacePlus (plaq4DEquivBoxCell2 L ⟨ρ, ν, ⟨v, hlt, hμ, hν⟩⟩) ρ hρ).1.1 = ν :=
      hDirEq hEr
    have hM : boxCell1EquivLink4D L (boxFaceMinus (plaq4DEquivBoxCell2 L ⟨ρ, ν, ⟨v, hlt, hμ, hν⟩⟩) ρ hρ) =
        ⟨ν, ⟨v, hν⟩⟩ := link4D_eq_of_eq hD1 rfl
    have hP : boxCell1EquivLink4D L (boxFacePlus (plaq4DEquivBoxCell2 L ⟨ρ, ν, ⟨v, hlt, hμ, hν⟩⟩) ρ hρ) =
        ⟨ν, ⟨stepSite v ρ hμ, by simpa [stepSite, ne_of_gt hlt] using hν⟩⟩ :=
      link4D_eq_of_eq hD2 (funext fun σ => by
        by_cases hσ : σ = ρ <;> simp [boxCell1EquivLink4D, boxFacePlus, boxStep, stepSite, plaq4DEquivBoxCell2, hσ])
    rw [hM, hP]; simp
  · have hEr : ({μ, ρ} : Finset (Fin 4)).erase ρ = {μ} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, h⟩ => h.resolve_right hx, fun hx => ⟨hx ▸ hne, Or.inl hx⟩⟩
    have hD1 : dir1Equiv.symm (boxFaceMinus (plaq4DEquivBoxCell2 L ⟨μ, ρ, ⟨v, hlt, hμ, hν⟩⟩) ρ hρ).1.1 = μ :=
      hDirEq hEr
    have hD2 : dir1Equiv.symm (boxFacePlus (plaq4DEquivBoxCell2 L ⟨μ, ρ, ⟨v, hlt, hμ, hν⟩⟩) ρ hρ).1.1 = μ :=
      hDirEq hEr
    have hM : boxCell1EquivLink4D L (boxFaceMinus (plaq4DEquivBoxCell2 L ⟨μ, ρ, ⟨v, hlt, hμ, hν⟩⟩) ρ hρ) =
        ⟨μ, ⟨v, hμ⟩⟩ := link4D_eq_of_eq hD1 rfl
    have hP : boxCell1EquivLink4D L (boxFacePlus (plaq4DEquivBoxCell2 L ⟨μ, ρ, ⟨v, hlt, hμ, hν⟩⟩) ρ hρ) =
        ⟨μ, ⟨stepSite v ρ hν, by simpa [stepSite, ne_of_lt hlt] using hμ⟩⟩ :=
      link4D_eq_of_eq hD2 (funext fun σ => by
        by_cases hσ : σ = ρ <;> simp [boxCell1EquivLink4D, boxFacePlus, boxStep, stepSite, plaq4DEquivBoxCell2, hσ])
    rw [hM, hP]; simp

/-- Plaquette perturbation on `LinkCfg U1 L` matching the 4D compact `U(1)` Villain model on `Λ_{L + 1}`. -/
def u1PlaqPerturb4D {L : Fin 4 → ℕ} (β : ℝ) (p : Z2D4.Plaq4D L) (U : LinkCfg U1 L) : ℝ :=
  villainPlaqPerturb β (boxPlaqAngle (fun μ => L μ + 1) (U ∘ boxCell1EquivLink4D L)
    (plaq4DEquivBoxCell2 L p))

lemma continuous_u1PlaqPerturb4D {L : Fin 4 → ℕ} {β : ℝ} (hβ : 0 < β) (p : Z2D4.Plaq4D L) :
    Continuous (u1PlaqPerturb4D (L := L) β p) :=
  (continuous_villainPlaqPerturb hβ).comp
    ((continuous_boxPlaqAngle _ _).comp (continuous_pi fun c => continuous_apply (boxCell1EquivLink4D L c)))

lemma u1PlaqPerturb4D_dep {L : Fin 4 → ℕ} (β : ℝ) (p : Z2D4.Plaq4D L) (U V : LinkCfg U1 L)
    (h : ∀ e ∈ plaq4DEdges p, U e = V e) : u1PlaqPerturb4D β p U = u1PlaqPerturb4D β p V := by
  unfold u1PlaqPerturb4D; congr 1; unfold boxPlaqAngle
  refine Finset.sum_congr rfl fun ρ _ => ?_
  by_cases hρ : ρ ∈ (plaq4DEquivBoxCell2 L p).1.1.1
  · simp only [dif_pos hρ, Function.comp_apply]
    obtain ⟨hM, hP⟩ := boxFace_mem_plaq4DEdges p ρ hρ
    rw [h _ hM, h _ hP]
  · simp [hρ]

lemma boxVillainWeight_eq_sqrt_mul_ppWeight {L : Fin 4 → ℕ} {β : ℝ} (hβ : 0 < β)
    (U : LinkCfg U1 L) :
    boxVillainWeight (fun μ => L μ + 1) β (U ∘ boxCell1EquivLink4D L) =
      (Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (Z2D4.Plaq4D L) *
        ppWeight (u1PlaqPerturb4D β) U := by
  set s : ℝ := Real.sqrt (1 / (2 * Real.pi * β))
  have hsNe : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  unfold boxVillainWeight ppWeight u1PlaqPerturb4D villainPlaqPerturb
  rw [← Fintype.prod_equiv (plaq4DEquivBoxCell2 L)
      (fun p => villainWeightU1 β (boxPlaqAngle _ (U ∘ boxCell1EquivLink4D L) (plaq4DEquivBoxCell2 L p)))
      (fun q => villainWeightU1 β (boxPlaqAngle _ (U ∘ boxCell1EquivLink4D L) q)) (fun _ => rfl),
    ← Finset.card_univ, ← Finset.prod_const]
  change (∏ p : Z2D4.Plaq4D L, _) = (∏ _p : Z2D4.Plaq4D L, s) * (∏ p : Z2D4.Plaq4D L, _)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  field_simp [hsNe]; ring

lemma integral_μBox4D_eq_integral_μLinkCfg (L : Fin 4 → ℕ) (f : BoxConfig4D (fun μ => L μ + 1) → ℝ) :
    ∫ A : BoxConfig4D (fun μ => L μ + 1), f A ∂(μBox4D (fun μ => L μ + 1)) =
      ∫ U : LinkCfg U1 L, f (U ∘ boxCell1EquivLink4D L) ∂(μLinkCfg u1HaarMeasure L) := by
  let eqv : LinkCfg U1 L ≃ᵐ BoxConfig4D (fun μ => L μ + 1) :=
    MeasurableEquiv.piCongrLeft (fun _ => U1) (boxCell1EquivLink4D L).symm
  have hmp : MeasurePreserving eqv (μLinkCfg u1HaarMeasure L) (μBox4D (fun μ => L μ + 1)) := by
    unfold μLinkCfg μBox4D
    exact measurePreserving_piCongrLeft (fun _ => u1HaarMeasure) (boxCell1EquivLink4D L).symm
  rw [← hmp.integral_comp' (g := f)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only; congr 1; funext c; simp [eqv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

lemma boxVillainWilsonExpect_re_im_eq_ppExpect {L : Fin 4 → ℕ} {β : ℝ} (hβ : 0 < β)
    (J : BCochain ℤ (fun μ => L μ + 1) 1) :
    (boxVillainWilsonExpect (fun μ => L μ + 1) β 1 J).re =
      ppExpect u1HaarMeasure (u1PlaqPerturb4D (L := L) β)
        (fun U => (boxWilsonLoop (fun μ => L μ + 1) 1 J (U ∘ boxCell1EquivLink4D L)).re) ∧
    ppExpect u1HaarMeasure (u1PlaqPerturb4D (L := L) β)
        (fun U => (boxWilsonLoop (fun μ => L μ + 1) 1 J (U ∘ boxCell1EquivLink4D L)).im) = 0 := by
  let L' : Fin 4 → ℕ := fun μ => L μ + 1
  let cS : ℝ := (Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (Z2D4.Plaq4D L)
  have hcS : cS ≠ 0 := (pow_pos (Real.sqrt_pos.mpr (by positivity)) _).ne'
  have hZ : boxVillainZ L' β = cS * ppZ u1HaarMeasure (u1PlaqPerturb4D (L := L) β) := by
    unfold boxVillainZ ppZ; rw [integral_μBox4D_eq_integral_μLinkCfg]
    dsimp only [L', cS]
    simp_rw [boxVillainWeight_eq_sqrt_mul_ppWeight hβ]
    rw [integral_const_mul]
  have hIntC : Integrable (fun A : BoxConfig4D L' =>
      boxWilsonLoop L' 1 J A * (boxVillainWeight L' β A : ℂ)) (μBox4D L') :=
    ((continuous_boxWilsonLoop L' 1 J).mul
      (Complex.continuous_ofReal.comp (continuous_finsetProd _ fun p _ =>
        (continuous_villainWeightU1 hβ).comp (continuous_boxPlaqAngle L' p)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRe : (boxVillainWilsonExpect L' β 1 J).re =
      ppExpect u1HaarMeasure (u1PlaqPerturb4D (L := L) β)
        (fun U => (boxWilsonLoop L' 1 J (U ∘ boxCell1EquivLink4D L)).re) := by
    unfold boxVillainWilsonExpect ppExpect
    rw [Complex.div_ofReal_re, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hIntC]
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [integral_μBox4D_eq_integral_μLinkCfg, hZ]
    have hEqInt : ∫ U : LinkCfg U1 L,
        (boxWilsonLoop L' 1 J (U ∘ boxCell1EquivLink4D L)).re *
          boxVillainWeight L' β (U ∘ boxCell1EquivLink4D L) ∂(μLinkCfg u1HaarMeasure L) =
        cS * ∫ U : LinkCfg U1 L,
          (boxWilsonLoop L' 1 J (U ∘ boxCell1EquivLink4D L)).re *
            ppWeight (u1PlaqPerturb4D (L := L) β) U ∂(μLinkCfg u1HaarMeasure L) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only [L', cS]; rw [boxVillainWeight_eq_sqrt_mul_ppWeight hβ]; ring
    rw [hEqInt]; exact mul_div_mul_left _ _ hcS
  have hIm : ppExpect u1HaarMeasure (u1PlaqPerturb4D (L := L) β)
      (fun U => (boxWilsonLoop L' 1 J (U ∘ boxCell1EquivLink4D L)).im) = 0 := by
    have h0 := boxVillainWilsonExpect_im_eq_zero L' β 1 J
    unfold boxVillainWilsonExpect at h0
    rw [Complex.div_ofReal_im, ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hIntC] at h0
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at h0
    rw [integral_μBox4D_eq_integral_μLinkCfg, hZ] at h0
    have hEqInt : ∫ U : LinkCfg U1 L,
        (boxWilsonLoop L' 1 J (U ∘ boxCell1EquivLink4D L)).im *
          boxVillainWeight L' β (U ∘ boxCell1EquivLink4D L) ∂(μLinkCfg u1HaarMeasure L) =
        cS * ∫ U : LinkCfg U1 L,
          (boxWilsonLoop L' 1 J (U ∘ boxCell1EquivLink4D L)).im *
            ppWeight (u1PlaqPerturb4D (L := L) β) U ∂(μLinkCfg u1HaarMeasure L) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only [L', cS]; rw [boxVillainWeight_eq_sqrt_mul_ppWeight hβ]; ring
    rw [hEqInt, mul_div_mul_left _ _ hcS] at h0
    exact h0
  exact ⟨hRe, hIm⟩

end U1BoxBridge

end
end SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
