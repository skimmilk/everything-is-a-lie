/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.U1CoulombEnergy
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.U1GeneralAreaLaw
import SymmetryPhysics.LatticeGauge.U1Coulomb.U1CoulombPerimeterLaw

/-!
# General-Loop Coulomb-Energy Lower and Upper Bounds for 4D Compact `U(1)` Villain LGT

Extends the half-integer reflection folding and exact spin-wave × monopole factorization of
`U1Coulomb` to **EVERY** finitely supported closed integer 1-current `J : ClosedCurrentZ4`
(arbitrary non-planar, multi-component, and multi-charge loops):

1. `u1CurrentBoxExpect_coulomb_lower_bound` & `u1BulkWilson_general_coulomb_lower_bound`:
   for EVERY `β ≥ 170` and EVERY `J : ClosedCurrentZ4`,
   `Real.exp (-(16 * (1 / (2 * β) + 1)) * coulombEnergy4D J) ≤ u1BulkWilson β J ≤ 1`.
   Note: the prefactor `16 * (1 / (2 * β) + 1)` is non-sharp and tends to `16` (not `0`) as
   `β → ∞`, inheriting the uniform monopole-suppression constant `+1` from `U1Coulomb`.
2. `u1CurrentBoxExpect_le_exp_neg_torusCoulombSum` & `u1BulkWilson_le_exp_neg_coulombEnergy`:
   for EVERY `β > 0` and EVERY `J : ClosedCurrentZ4`, the monopole factor satisfies `≤ 1` and
   zero-extension from `Λ_N` to `T⁴(2N)` bounds the box spin-wave energy from below by
   `torusCoulombSum N J.1`, yielding the sharp-exponent free-photon upper bound
   `u1BulkWilson β J ≤ Real.exp (-(1 / (2 * β)) * coulombEnergy4D J)` with `1 / (2 * β) → 0`.
3. `coulombEnergy4D_rectCurrentZ4_le` & `u1BulkWilson_general_coulomb_lower_bound_rect`:
   for any `R × T` rectangular current of charge `q`, `coulombEnergy4D (rectCurrentZ4 v₀ q R T) ≤ (27/4) q² (2R + 2T)`,
   recovering the exact `16 * (27/4) = 108` perimeter constant of `U1Deconfinement`.
-/

open scoped Real BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.GeneralLoopBounds

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-! ### 1. Zero-Extension of Box Cochains to `T⁴(2N)` & Folding Spin-Wave Bound -/

/-- Zero-extension of a real 1-cochain on `Λ_N` to a real 1-cochain on `T⁴(2N)`. -/
def torusCurrentOfBoxR (N : ℕ) (Jb : BCochain ℝ (isoL N) 1) : SCochain ℝ (isoL (2 * N)) 1 :=
  fun c =>
    if h : (∀ ν : Fin 4, (c.2 ν).val < N) ∧ (∀ ρ ∈ c.1.1, (c.2 ρ).val + 1 < N) then
      Jb ⟨(c.1, fun ν => ⟨(c.2 ν).val, h.1 ν⟩), fun ρ hρ => h.2 ρ hρ⟩
    else 0

/-- Zero-extension of an integer 1-cochain on `Λ_N` to a real 1-cochain on `T⁴(2N)`. -/
def torusCurrentOfBox (N : ℕ) (Jb : BCochain ℤ (isoL N) 1) : SCochain ℝ (isoL (2 * N)) 1 :=
  torusCurrentOfBoxR N (fun e => (Jb e : ℝ))

/-- Zero-extension of a real 2-cochain on `Λ_N` to a real 2-cochain on `T⁴(2N)`. -/
def torusForm2OfBox (N : ℕ) (B : BCochain ℝ (isoL N) 2) : SCochain ℝ (isoL (2 * N)) 2 :=
  fun p =>
    if h : (∀ ν : Fin 4, (p.2 ν).val < N) ∧ (∀ ρ ∈ p.1.1, (p.2 ρ).val + 1 < N) then
      B ⟨(p.1, fun ν => ⟨(p.2 ν).val, h.1 ν⟩), fun ρ hρ => h.2 ρ hρ⟩
    else 0

/-- Zero-extension of an integer 2-cochain on `Λ_N` to a real 2-cochain on `T⁴(2N)`. -/
def torusSurfaceOfBox (N : ℕ) (S : BCochain ℤ (isoL N) 2) : SCochain ℝ (isoL (2 * N)) 2 :=
  torusForm2OfBox N (fun p => (S p : ℝ))

lemma torusCurrentOfBoxR_embBoxCell {N : ℕ} (hN : 1 ≤ N) (Jb : BCochain ℝ (isoL N) 1)
    (e : BoxCell (isoL N) 1) : torusCurrentOfBoxR N Jb (embBoxCell N e) = Jb e := by
  have hVal : ∀ ν : Fin 4, (((e.1.2 ν).val : ZMod (2 * N))).val = (e.1.2 ν).val := fun ν =>
    ZMod.val_natCast_of_lt (by have := (e.1.2 ν).isLt; dsimp only [isoL] at this; omega)
  unfold torusCurrentOfBoxR
  rw [dif_pos ⟨fun ν => by dsimp only [embBoxCell]; rw [hVal ν]; exact (e.1.2 ν).isLt,
      fun ρ hρ => by dsimp only [embBoxCell]; rw [hVal ρ]; exact e.2 ρ hρ⟩]
  exact congrArg Jb (boxCell_ext rfl fun ν => hVal ν)

lemma torusCurrentOfBox_embBoxCell {N : ℕ} (hN : 1 ≤ N) (Jb : BCochain ℤ (isoL N) 1)
    (e : BoxCell (isoL N) 1) : torusCurrentOfBox N Jb (embBoxCell N e) = (Jb e : ℝ) :=
  torusCurrentOfBoxR_embBoxCell hN (fun c => (Jb c : ℝ)) e

lemma torusCurrentOfBox_eq_zero_of_ge {N : ℕ} (Jb : BCochain ℤ (isoL N) 1)
    {c : Cell (isoL (2 * N)) 1} {ν : Fin 4} (hGe : N ≤ (c.2 ν).val) :
    torusCurrentOfBox N Jb c = 0 := by
  unfold torusCurrentOfBox torusCurrentOfBoxR; exact dif_neg fun h => by have := h.1 ν; omega

/-- Exact `ℓ²` isometry of zero-extension `torusForm2OfBox N`: `‖torusForm2OfBox N B‖₂² = ‖B‖₂²`. -/
lemma cochainDot_torusForm2OfBox {N : ℕ} (hN : 1 ≤ N) (B : BCochain ℝ (isoL N) 2) :
    have : NeZero (2 * N) := ⟨by omega⟩
    cochainDot ℝ (torusForm2OfBox N B) (torusForm2OfBox N B) = bDot ℝ B B := by
  have : NeZero (2 * N) := ⟨by omega⟩
  have hVal : ∀ (p : BoxCell (isoL N) 2) (ν : Fin 4), (((p.1.2 ν).val : ZMod (2 * N))).val = (p.1.2 ν).val := fun p ν =>
    ZMod.val_natCast_of_lt (by have := (p.1.2 ν).isLt; dsimp only [isoL] at this; omega)
  have hEmbVal : ∀ p : BoxCell (isoL N) 2, torusForm2OfBox N B (embBoxCell N p) = B p := fun p => by
    unfold torusForm2OfBox
    rw [dif_pos ⟨fun ν => by dsimp only [embBoxCell]; rw [hVal p ν]; exact (p.1.2 ν).isLt,
      fun ρ hρ => by dsimp only [embBoxCell]; rw [hVal p ρ]; exact p.2 ρ hρ⟩]
    exact congrArg B (boxCell_ext rfl fun ν => hVal p ν)
  have hInj : Function.Injective (embBoxCell (k := 2) N) := fun p₁ p₂ hEq =>
    boxCell_ext (congrArg (fun c : Cell (isoL (2 * N)) 2 => c.1.1) hEq) fun ν => by
      have hZ := congrFun (congrArg Prod.snd hEq) ν; dsimp only [embBoxCell] at hZ
      rw [← hVal p₁ ν, ← hVal p₂ ν, hZ]
  dsimp only; unfold cochainDot bDot
  have hImg : (Finset.univ.image (embBoxCell (k := 2) N)) = Finset.univ.filter fun c : Cell (isoL (2 * N)) 2 =>
      (∀ ν : Fin 4, (c.2 ν).val < N) ∧ (∀ ρ ∈ c.1.1, (c.2 ρ).val + 1 < N) := by
    ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨by rintro ⟨p, rfl⟩; exact ⟨fun ν => by dsimp only [embBoxCell]; rw [hVal p ν]; exact (p.1.2 ν).isLt,
        fun ρ hρ => by dsimp only [embBoxCell]; rw [hVal p ρ]; exact p.2 ρ hρ⟩,
      fun hIn => ⟨⟨(c.1, fun ν => ⟨(c.2 ν).val, hIn.1 ν⟩), fun ρ hρ => hIn.2 ρ hρ⟩,
        Prod.ext rfl (funext fun ν => ZMod.natCast_zmod_val (c.2 ν))⟩⟩
  have hOut : ∑ c ∈ Finset.univ.filter (fun c : Cell (isoL (2 * N)) 2 =>
      ¬((∀ ν : Fin 4, (c.2 ν).val < N) ∧ (∀ ρ ∈ c.1.1, (c.2 ρ).val + 1 < N))),
      torusForm2OfBox N B c * torusForm2OfBox N B c = 0 :=
    Finset.sum_eq_zero fun c hc => by unfold torusForm2OfBox; rw [dif_neg (Finset.mem_filter.mp hc).2, mul_zero]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun c : Cell (isoL (2 * N)) 2 => (∀ ν : Fin 4, (c.2 ν).val < N) ∧ (∀ ρ ∈ c.1.1, (c.2 ρ).val + 1 < N)),
    hOut, add_zero, ← hImg, Finset.sum_image (fun _ _ _ _ h => hInj h)]
  exact Finset.sum_congr rfl fun p _ => by rw [hEmbVal p]

/-- The torus codifferential of `torusForm2OfBox N B` equals `torusCurrentOfBoxR N (bdAdj 1 B)`
everywhere on `T⁴(2N)`. -/
lemma sdAdj_torusForm2OfBox {N : ℕ} (hN : 2 ≤ N) (B : BCochain ℝ (isoL N) 2) :
    have : NeZero (2 * N) := ⟨by omega⟩
    sdAdj ℝ (isoL (2 * N)) 1 (torusForm2OfBox N B) = torusCurrentOfBoxR N (bdAdj ℝ (isoL N) 1 B) := by
  have : NeZero (2 * N) := ⟨by omega⟩
  ext c; rcases c with ⟨I, x⟩
  by_cases hIn : (∀ ν : Fin 4, (x ν).val < N) ∧ (∀ ρ ∈ I.1, (x ρ).val + 1 < N)
  · let e : BoxCell (isoL N) 1 := ⟨(I, fun ν => ⟨(x ν).val, hIn.1 ν⟩), fun ρ hρ => hIn.2 ρ hρ⟩
    have hEmb : embBoxCell N e = (I, x) := Prod.ext rfl (funext fun ν => by
      dsimp only [embBoxCell, e]; exact ZMod.natCast_zmod_val (x ν))
    rw [← hEmb, torusCurrentOfBoxR_embBoxCell (by omega) _ e, hEmb]
    simp only [sdAdj, bdAdj, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases hμ : μ ∉ I.1
    · rw [dif_pos hμ, dif_pos hμ]; congr 1
      have hBack : torusForm2OfBox N B (⟨insert μ I.1, card_insert_of_not_mem I.2 hμ⟩, x - stepVec (isoL (2 * N)) μ) =
          if hpos : 0 < (x μ).val then B (boxCofaceBack e μ hμ hpos) else 0 := by
        by_cases hpos : 0 < (x μ).val
        · rw [dif_pos hpos]
          have hSubVal : ((x - stepVec (isoL (2 * N)) μ) μ).val = (x μ).val - 1 := by
            simp only [Pi.sub_apply, stepVec, Pi.single_eq_same]
            exact zmod_sub_one_val fun h0 => by have := (ZMod.val_eq_zero _).mpr h0; omega
          have hOther : ∀ ν : Fin 4, ν ≠ μ → (x - stepVec (isoL (2 * N)) μ) ν = x ν := fun ν hν => by
            simp [stepVec, hν]
          have hC : (∀ ν : Fin 4, ((x - stepVec (isoL (2 * N)) μ) ν).val < N) ∧
              (∀ ρ ∈ insert μ I.1, ((x - stepVec (isoL (2 * N)) μ) ρ).val + 1 < N) := by
            refine ⟨fun ν => ?_, fun ρ hρ => ?_⟩
            · by_cases hν : ν = μ; (subst hν; rw [hSubVal]; have := hIn.1 ν; omega)
              rw [hOther ν hν]; exact hIn.1 ν
            · rcases Finset.mem_insert.mp hρ with rfl | hρI
              · rw [hSubVal]; have := hIn.1 ρ; omega
              · rw [hOther ρ (fun h => hμ (h ▸ hρI))]; exact hIn.2 ρ hρI
          unfold torusForm2OfBox; rw [dif_pos hC]
          refine congrArg B (boxCell_ext rfl fun ν => ?_)
          dsimp only [boxCofaceBack, e]
          by_cases hν : ν = μ
          · subst hν; rw [boxStepBack_self]; exact hSubVal
          · simp [boxStepBack, hν, hOther ν hν]
        · rw [dif_neg hpos]; unfold torusForm2OfBox; refine dif_neg fun hC => ?_
          have h0 : x μ = 0 := (ZMod.val_eq_zero _).mp (by omega)
          have hNeg : ((x - stepVec (isoL (2 * N)) μ) μ).val = 2 * N - 1 := by
            simp only [Pi.sub_apply, stepVec, Pi.single_eq_same, h0, zero_sub]
            have h := zmod_neg_sub_val (N := N) (a := 0) (k := 1) (by omega) (by omega)
            simpa using h
          have hC1 := hC.1 μ; dsimp only at hC1; omega
      have hFwd : torusForm2OfBox N B (⟨insert μ I.1, card_insert_of_not_mem I.2 hμ⟩, x) =
          if hlt : (x μ).val + 1 < N then B (boxCofaceFwd e μ hμ hlt) else 0 := by
        by_cases hlt : (x μ).val + 1 < N
        · rw [dif_pos hlt]
          have hC : (∀ ν : Fin 4, (x ν).val < N) ∧ (∀ ρ ∈ insert μ I.1, (x ρ).val + 1 < N) :=
            ⟨hIn.1, fun ρ hρ => (Finset.mem_insert.mp hρ).elim (fun h => h ▸ hlt) (hIn.2 ρ)⟩
          unfold torusForm2OfBox; rw [dif_pos hC]; rfl
        · rw [dif_neg hlt]; unfold torusForm2OfBox; exact dif_neg fun hC => hlt (hC.2 μ (Finset.mem_insert_self _ _))
      rw [hBack, hFwd]
    · dsimp only [e]; rw [dif_neg hμ, dif_neg hμ]
  · unfold torusCurrentOfBoxR; rw [dif_neg hIn]
    simp only [sdAdj, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases hμ : μ ∉ I.1
    · rw [dif_pos hμ]
      have hFwd0 : torusForm2OfBox N B (⟨insert μ I.1, card_insert_of_not_mem I.2 hμ⟩, x) = 0 := by
        unfold torusForm2OfBox; exact dif_neg fun hC => hIn ⟨hC.1, fun ρ hρ => hC.2 ρ (Finset.mem_insert_of_mem hρ)⟩
      have hBack0 : torusForm2OfBox N B (⟨insert μ I.1, card_insert_of_not_mem I.2 hμ⟩, x - stepVec (isoL (2 * N)) μ) = 0 := by
        unfold torusForm2OfBox; refine dif_neg fun hC => hIn ?_
        have hOther : ∀ ν : Fin 4, ν ≠ μ → (x - stepVec (isoL (2 * N)) μ) ν = x ν := fun ν hν => by simp [stepVec, hν]
        have hXμ : (x μ).val < N := by
          by_contra hGe; push Not at hGe
          have hNe0 : x μ ≠ 0 := fun h0 => by have := (ZMod.val_eq_zero _).mpr h0; omega
          have hSub : ((x - stepVec (isoL (2 * N)) μ) μ).val = (x μ).val - 1 := by
            simp only [Pi.sub_apply, stepVec, Pi.single_eq_same]; exact zmod_sub_one_val hNe0
          have hM := hC.2 μ (Finset.mem_insert_self _ _); dsimp only at hM; omega
        exact ⟨fun ν => by by_cases hν : ν = μ; (subst hν; exact hXμ); rw [← hOther ν hν]; exact hC.1 ν,
          fun ρ hρ => by rw [← hOther ρ (fun h => hμ (h ▸ hρ))]; exact hC.2 ρ (Finset.mem_insert_of_mem hρ)⟩
      rw [hBack0, hFwd0, sub_self, mul_zero]
    · rw [dif_neg hμ]

/-- The torus codifferential of `torusSurfaceOfBox N S` equals `torusCurrentOfBox N (bdAdj 1 S)`
everywhere on `T⁴(2N)`. -/
lemma sdAdj_torusSurfaceOfBox {N : ℕ} (hN : 2 ≤ N) (S : BCochain ℤ (isoL N) 2) :
    have : NeZero (2 * N) := ⟨by omega⟩
    sdAdj ℝ (isoL (2 * N)) 1 (torusSurfaceOfBox N S) = torusCurrentOfBox N (bdAdj ℤ (isoL N) 1 S) := by
  have : NeZero (2 * N) := ⟨by omega⟩
  unfold torusSurfaceOfBox torusCurrentOfBox
  rw [sdAdj_torusForm2OfBox hN]
  congr 1; ext e; simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> push_cast <;> ring

/-- Exact zero-mean property of `torusCurrentOfBox N (bdAdj 1 S)` on `T⁴(2N)`. -/
lemma torusCurrentOfBox_zeroMean {N : ℕ} (hN : 2 ≤ N) (S : BCochain ℤ (isoL N) 2) (μ : Fin 4) :
    have : NeZero (2 * N) := ⟨by omega⟩
    ∑ x : Vertex (isoL (2 * N)), torusCurrentOfBox N (bdAdj ℤ (isoL N) 1 S) (edgeCell (isoL (2 * N)) μ x) = 0 := by
  have : NeZero (2 * N) := ⟨by omega⟩
  rw [← sdAdj_torusSurfaceOfBox hN S]
  simp only [sdAdj, LinearMap.coe_mk, AddHom.coe_mk, edgeCell]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun ν _ => ?_
  by_cases hν : ν ∉ (dir1 μ).1
  · simp only [dif_pos hν, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hShift : ∑ x : Vertex (isoL (2 * N)),
        torusSurfaceOfBox N S (⟨insert ν (dir1 μ).1, card_insert_of_not_mem (dir1 μ).2 hν⟩, x - stepVec (isoL (2 * N)) ν) =
        ∑ x : Vertex (isoL (2 * N)),
        torusSurfaceOfBox N S (⟨insert ν (dir1 μ).1, card_insert_of_not_mem (dir1 μ).2 hν⟩, x) :=
      Fintype.sum_equiv (Equiv.subRight (stepVec (isoL (2 * N)) ν)) _ _ fun _ => rfl
    rw [hShift, sub_self, mul_zero]
  · simp [dif_neg hν]

/-- Exact Fourier norm agreement between `torusCurrentOfBox N (restrictCurrentToBox lo (isoL N) J.1)`
on `T⁴(2N)` and the `ℤ⁴` Fourier transform `currentFourier J.1`. -/
lemma norm_fourierCoeff1_torusCurrentOfBox (lo : SiteZ4) {N : ℕ} (hN : 2 ≤ N)
    {J : ClosedCurrentZ4} (hIn : CurrentInBoxU1 lo (isoL N) J.1) (μ : Fin 4)
    (p : Vertex (isoL (2 * N))) :
    have : NeZero (2 * N) := ⟨by omega⟩
    ‖fourierCoeff1 (2 * N) (torusCurrentOfBox N (restrictCurrentToBox lo (isoL N) J.1)) μ p‖ =
      ‖currentFourier J.1 μ (fun ν => 2 * Real.pi * ((p ν).val : ℝ) / (2 * N : ℝ))‖ := by
  have : NeZero (2 * N) := ⟨by omega⟩
  let k : Fin 4 → ℝ := fun ν => 2 * Real.pi * ((p ν).val : ℝ) / (2 * N : ℝ)
  let phase : ℂ := Complex.exp (-(Complex.I * ∑ ν : Fin 4, (lo ν : ℂ) * (k ν : ℂ)))
  have hPhaseNorm : ‖phase‖ = 1 := by
    dsimp only [phase]
    rw [show -(Complex.I * ∑ ν : Fin 4, (lo ν : ℂ) * (k ν : ℂ)) =
      ((-(∑ ν : Fin 4, (lo ν : ℝ) * k ν) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  suffices hEq : currentFourier J.1 μ k =
      phase * fourierCoeff1 (2 * N) (torusCurrentOfBox N (restrictCurrentToBox lo (isoL N) J.1)) μ p by
    rw [hEq, norm_mul, hPhaseNorm, one_mul]
  unfold currentFourier fourierCoeff1
  rw [Finset.mul_sum]
  let S_box : Finset (Vertex (isoL (2 * N))) :=
    Finset.univ.filter fun x => (∀ ν : Fin 4, (x ν).val < N) ∧ (x μ).val + 1 < N
  have hZeroOut : ∀ x ∈ (Finset.univ : Finset (Vertex (isoL (2 * N)))), x ∉ S_box →
      phase * ((torusCurrentOfBox N (restrictCurrentToBox lo (isoL N) J.1) (edgeCell (isoL (2 * N)) μ x) : ℝ) : ℂ) *
        star (torusChar (2 * N) p x) = 0 := fun x _ hx => by
    have hNot : ¬((∀ ν : Fin 4, ((edgeCell (isoL (2 * N)) μ x).2 ν).val < N) ∧
        ∀ ρ ∈ (edgeCell (isoL (2 * N)) μ x).1.1, ((edgeCell (isoL (2 * N)) μ x).2 ρ).val + 1 < N) := fun h =>
      hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2 μ (by simp [edgeCell, dir1])⟩)
    unfold torusCurrentOfBox torusCurrentOfBoxR; rw [dif_neg hNot]; simp
  have hEqBox : (∑ x : Vertex (isoL (2 * N)),
      phase * ((torusCurrentOfBox N (restrictCurrentToBox lo (isoL N) J.1) (edgeCell (isoL (2 * N)) μ x) : ℝ) : ℂ) *
        star (torusChar (2 * N) p x)) =
      ∑ x ∈ S_box, phase * ((torusCurrentOfBox N (restrictCurrentToBox lo (isoL N) J.1) (edgeCell (isoL (2 * N)) μ x) : ℝ) : ℂ) *
        star (torusChar (2 * N) p x) :=
    (Finset.sum_subset (Finset.subset_univ S_box) hZeroOut).symm
  simp_rw [← mul_assoc]; rw [hEqBox]
  let embV : Vertex (isoL (2 * N)) → LinkZ4 := fun x => (μ, fun ν => lo ν + ((x ν).val : ℤ))
  have hSubImg : J.1.support.filter (fun e : LinkZ4 => e.1 = μ) ⊆ S_box.image embV := fun e he => by
    rcases Finset.mem_filter.mp he with ⟨heSupp, heDir⟩
    have hBox := hIn e heSupp
    rcases e with ⟨d, y⟩; dsimp only at heDir; subst heDir
    let x : Vertex (isoL (2 * N)) := fun ν => (((y ν - lo ν).toNat : ℕ) : ZMod (2 * N))
    have hxVal : ∀ ν : Fin 4, (x ν).val = (y ν - lo ν).toNat := fun ν =>
      ZMod.val_natCast_of_lt (by have hν := hBox ν; dsimp only [isoL] at hν ⊢; split_ifs at hν <;> omega)
    refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun ν => by rw [hxVal ν]; have hν := hBox ν; dsimp only [isoL] at hν; split_ifs at hν <;> omega,
      by rw [hxVal d]; have hd := hBox d; dsimp only [isoL] at hd; simp at hd; omega⟩,
      Prod.ext rfl (funext fun ν => by dsimp only [embV]; rw [hxVal ν]; have hν := hBox ν; dsimp only at hν; omega)⟩
  have hEmbInj : Set.InjOn embV S_box := fun x₁ _ x₂ _ hEq => funext fun ν => by
    have hν := congrFun (congrArg Prod.snd hEq) ν; dsimp only [embV] at hν
    exact ZMod.val_injective (2 * N) (by omega)
  rw [Finset.sum_subset hSubImg fun e heImg hNot => by
    rcases Finset.mem_image.mp heImg with ⟨x, _, rfl⟩
    have h0 : J.1 (embV x) = 0 := by
      by_contra hne; exact hNot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, rfl⟩)
    simp [h0]]
  rw [Finset.sum_image hEmbInj]
  refine Finset.sum_congr rfl fun x hx => ?_
  rcases Finset.mem_filter.mp hx with ⟨_, hxLt, hxμ⟩
  have hCond : (∀ ν : Fin 4, (x ν).val < N) ∧ (∀ ρ ∈ (dir1 μ).1, (x ρ).val + 1 < N) :=
    ⟨hxLt, fun ρ hρ => by rw [show ρ = μ by simpa [dir1] using hρ]; exact hxμ⟩
  have hValEq : torusCurrentOfBox N (restrictCurrentToBox lo (isoL N) J.1) (edgeCell (isoL (2 * N)) μ x) = (J.1 (embV x) : ℝ) := by
    unfold torusCurrentOfBox torusCurrentOfBoxR edgeCell; rw [dif_pos hCond]
    simp only [restrictCurrentToBox, embedBoxCell1, embV]
    congr 2; exact Prod.ext (dir1Equiv.symm_apply_apply μ) rfl
  rw [hValEq, Complex.ofReal_intCast]
  have hChar : Complex.exp (-(Complex.I * ∑ ν : Fin 4, ((embV x).2 ν : ℂ) * (k ν : ℂ))) =
      phase * star (torusChar (2 * N) p x) := by
    have hStar : star (torusChar (2 * N) p x) =
        Complex.exp (-(Complex.I * ∑ ν : Fin 4, ((x ν).val : ℂ) * (k ν : ℂ))) := by
      unfold torusChar; rw [Complex.star_def, ← Complex.exp_conj]; congr 1
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast, map_sum, k]
      push_cast; simp_rw [Finset.mul_sum, Finset.sum_div]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [hStar]; dsimp only [phase, embV]; rw [← Complex.exp_add]; congr 1
    push_cast; simp_rw [add_mul, Finset.sum_add_distrib]; ring
  rw [hChar]; ring

/-- Universal monopole suppression upper bound `monopoleExpect L β q S ≤ 1` (`∀ β > 0`). -/
private lemma monopoleExpect_le_one (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {β : ℝ} (hβ : 0 < β)
    (q : ℤ) (S : BCochain ℤ L 2) : monopoleExpect L β q S ≤ 1 := by
  unfold monopoleExpect
  have hSum := summable_monopole_weight L hβ
  have hDenPos : 0 < ∑' ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 },
      Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) :=
    lt_of_lt_of_le (Real.exp_pos _) (hSum.le_tsum ⟨0, map_zero _⟩ fun _ _ => (Real.exp_pos _).le)
  rw [div_le_one hDenPos]
  have hSumCos : Summable fun ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 } =>
      Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) (monopolePhaseVec L q S)) :=
    hSum.of_norm_bounded fun ρ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  exact hSumCos.tsum_le_tsum (fun ρ => mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)) hSum

/-- Two-sided spin-wave energy sandwich comparing the box spin-wave field on `Λ_N` to
`torusCoulombSum N J.1` on `T⁴(2N)`: `torusCoulombSum N J.1 ≤ ‖B_box‖₂² ≤ 16 * torusCoulombSum N J.1`. -/
private lemma box_spinWaveEnergy_sandwich (lo : SiteZ4) {N : ℕ} (hN : 2 ≤ N)
    {J : ClosedCurrentZ4} (hIn : CurrentInBoxU1 lo (isoL N) J.1) {S : BCochain ℤ (isoL N) 2}
    (hS : bdAdj ℤ (isoL N) 1 S = restrictCurrentToBox lo (isoL N) J.1) :
    have : NeZero N := ⟨by omega⟩
    torusCoulombSum N J.1 ≤ bDot ℝ (spinWaveField2 (isoL N) (fun p => (S p : ℝ)))
        (spinWaveField2 (isoL N) (fun p => (S p : ℝ))) ∧
    bDot ℝ (spinWaveField2 (isoL N) (fun p => (S p : ℝ)))
        (spinWaveField2 (isoL N) (fun p => (S p : ℝ))) ≤ 16 * torusCoulombSum N J.1 := by
  have : NeZero N := ⟨by omega⟩
  have : NeZero (2 * N) := ⟨by omega⟩
  let Jb : BCochain ℤ (isoL N) 1 := restrictCurrentToBox lo (isoL N) J.1
  let Jt : SCochain ℝ (isoL (2 * N)) 1 := torusCurrentOfBox N Jb
  let Jzm : ZeroMean1 (isoL (2 * N)) :=
    ⟨WithLp.toLp 2 Jt, fun μ => by rw [show Jt = torusCurrentOfBox N (bdAdj ℤ (isoL N) 1 S) by rw [hS]]; exact torusCurrentOfBox_zeroMean hN S μ⟩
  obtain ⟨Φ, hΦ⟩ := exists_spinWave_solve (isoL (2 * N)) Jzm
  let B₀ : SCochain ℝ (isoL (2 * N)) 2 := sd ℝ (isoL (2 * N)) 1 Φ.1.ofLp
  have hAdjJ : sdAdj ℝ (isoL (2 * N)) 0 Jzm.1.ofLp = 0 := by
    change sdAdj ℝ (isoL (2 * N)) 0 Jt = 0
    rw [show Jt = sdAdj ℝ (isoL (2 * N)) 1 (torusSurfaceOfBox N S) by rw [sdAdj_torusSurfaceOfBox hN S, hS]]
    exact sdAdj_comp_sdAdj ℝ (torusSurfaceOfBox N S)
  have hLapΦ : hodgeLap1 ℝ (isoL (2 * N)) Φ.1.ofLp = Jzm.1.ofLp := congrArg (fun X : ZeroMean1 (isoL (2 * N)) => X.1.ofLp) hΦ
  have hLongZero : sd ℝ (isoL (2 * N)) 0 (sdAdj ℝ (isoL (2 * N)) 0 Φ.1.ofLp) = 0 := by
    have h1 : sdAdj ℝ (isoL (2 * N)) 0 (sd ℝ (isoL (2 * N)) 0 (sdAdj ℝ (isoL (2 * N)) 0 Φ.1.ofLp)) = 0 := by
      have h0 : sdAdj ℝ (isoL (2 * N)) 0 (hodgeLap1 ℝ (isoL (2 * N)) Φ.1.ofLp) = 0 := by rw [hLapΦ, hAdjJ]
      simp only [hodgeLap1, LinearMap.add_apply, LinearMap.comp_apply, map_add, sdAdj_comp_sdAdj, add_zero] at h0; exact h0
    have hDot : cochainDot ℝ (sd ℝ (isoL (2 * N)) 0 (sdAdj ℝ (isoL (2 * N)) 0 Φ.1.ofLp))
        (sd ℝ (isoL (2 * N)) 0 (sdAdj ℝ (isoL (2 * N)) 0 Φ.1.ofLp)) = 0 := by
      rw [cochainDot_sd_eq_sdAdj, h1]; unfold cochainDot; simp
    ext e; exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_self_nonneg _).mp hDot e (Finset.mem_univ e))
  have hAdjB₀ : sdAdj ℝ (isoL (2 * N)) 1 B₀ = Jt := by
    change sdAdj ℝ (isoL (2 * N)) 1 (sd ℝ (isoL (2 * N)) 1 Φ.1.ofLp) = Jzm.1.ofLp
    rw [← hLapΦ]; simp only [hodgeLap1, LinearMap.add_apply, LinearMap.comp_apply, hLongZero, zero_add]
  have hB₀Dot : cochainDot ℝ B₀ B₀ = torusCoulombSum N J.1 := by
    have hEq1 : cochainDot ℝ B₀ B₀ = spinWaveGreenForm (isoL (2 * N)) Jzm := by
      rw [spinWaveGreenForm_eq_of_solve (isoL (2 * N)) hΦ, inner_zeroMean1_eq_cochainDot]
      change cochainDot ℝ (sd ℝ (isoL (2 * N)) 1 Φ.1.ofLp) (sd ℝ (isoL (2 * N)) 1 Φ.1.ofLp) = cochainDot ℝ Jzm.1.ofLp Φ.1.ofLp
      rw [cochainDot_sd_eq_sdAdj, show sdAdj ℝ (isoL (2 * N)) 1 (sd ℝ (isoL (2 * N)) 1 Φ.1.ofLp) = Jzm.1.ofLp from hAdjB₀]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hEq1, spinWaveGreenForm_eq_fourier (2 * N) (by omega) Jzm]
    unfold torusCoulombSum; rw [dif_neg (by omega : N ≠ 0)]
    push_cast; congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun μ _ => by
      rw [show Jzm.1.ofLp = Jt from rfl, norm_fourierCoeff1_torusCurrentOfBox lo hN hIn μ p]
  let SR : BCochain ℝ (isoL N) 2 := fun p => (S p : ℝ)
  have hAdjSR : bdAdj ℝ (isoL N) 1 (spinWaveField2 (isoL N) SR) = (fun e => (Jb e : ℝ)) := by
    rw [bdAdj_spinWaveField2 (isoL N) SR]; ext e
    dsimp only [Jb]; rw [← hS]; simp only [SR, bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_; split_ifs <;> push_cast <;> ring
  constructor
  · -- Lower bound: zero-extension `B_ext` of `spinWaveField2 SR` to `T⁴(2N)` has `sdAdj B_ext = Jt = sdAdj B₀`.
    let B_ext : SCochain ℝ (isoL (2 * N)) 2 := torusForm2OfBox N (spinWaveField2 (isoL N) SR)
    have hAdjExt : sdAdj ℝ (isoL (2 * N)) 1 B_ext = Jt := by
      rw [sdAdj_torusForm2OfBox hN, hAdjSR]; rfl
    have hOrth : cochainDot ℝ B₀ (B_ext - B₀) = 0 := by
      dsimp only [B₀]; rw [cochainDot_sd_eq_sdAdj, map_sub, hAdjExt, hAdjB₀, sub_self]; unfold cochainDot; simp
    have hPyth : cochainDot ℝ B_ext B_ext = cochainDot ℝ B₀ B₀ + cochainDot ℝ (B_ext - B₀) (B_ext - B₀) := by
      conv_lhs => rw [show B_ext = B₀ + (B_ext - B₀) by abel]
      unfold cochainDot
      have hCross : ∑ c, B₀ c * (B_ext - B₀) c = 0 := hOrth
      have hExp : ∀ c, (B₀ + (B_ext - B₀)) c * (B₀ + (B_ext - B₀)) c =
          B₀ c * B₀ c + 2 * (B₀ c * (B_ext - B₀) c) + (B_ext - B₀) c * (B_ext - B₀) c := fun c => by
        simp only [Pi.add_apply]; ring
      simp_rw [hExp, Finset.sum_add_distrib, ← Finset.mul_sum, hCross]; ring
    have hDotNn : 0 ≤ cochainDot ℝ (B_ext - B₀) (B_ext - B₀) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [← hB₀Dot, ← cochainDot_torusForm2OfBox (by omega : 1 ≤ N)]; linarith
  · -- Upper bound: 16-fold method-of-images restriction `B = restrictBox2 (fold2 B₀)` has `bdAdj B = Jb`.
    let B : BCochain ℝ (isoL N) 2 := restrictBox2 N (fold2 N B₀)
    have hBAdj : bdAdj ℝ (isoL N) 1 B = (fun e => (Jb e : ℝ)) := by
      ext e; rw [bdAdj_restrict_fold2 N hN B₀ e]
      have hSumAdj : sdAdj ℝ (isoL (2 * N)) 1 (fold2 N B₀) (embBoxCell N e) =
          ∑ g : Fin 4 → Bool, reflectCochain N g Jt (embBoxCell N e) := by
        have hLin : fold2 N B₀ = ∑ g : Fin 4 → Bool, reflectCochain N g B₀ := by ext p; simp [fold2]
        rw [hLin, map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun g _ => by rw [sdAdj_reflectCochain, hAdjB₀]
      rw [hSumAdj, Finset.sum_eq_single (fun _ => false)]
      · have hId : reflectCochain N (fun _ => false) Jt (embBoxCell N e) = Jt (embBoxCell N e) := by
          unfold reflectCochain reflectSign reflectCell; simp
        rw [hId]; exact torusCurrentOfBox_embBoxCell (by omega) Jb e
      · intro g _ hgNe
        obtain ⟨μ, hμg⟩ : ∃ μ : Fin 4, g μ = true := by
          by_contra h; push Not at h; exact hgNe (funext fun μ => Bool.eq_false_iff.mpr (h μ))
        unfold reflectCochain; refine mul_eq_zero_of_right _ (torusCurrentOfBox_eq_zero_of_ge Jb (ν := μ) ?_)
        unfold reflectCell; simp only [hμg, ↓reduceIte]
        by_cases hm : μ ∈ (embBoxCell N e).1.1
        · rw [if_pos hm]; dsimp only [embBoxCell]
          have hValid : (e.1.2 μ).val + 1 < N := e.2 μ hm
          have h := zmod_neg_sub_val (N := N) (a := (e.1.2 μ).val) (k := 2) (by omega) (by omega)
          norm_num at h; change N ≤ (-((e.1.2 μ).val : ZMod (2 * N)) - 2).val; rw [h]; omega
        · rw [if_neg hm]; dsimp only [embBoxCell]
          have hLt : (e.1.2 μ).val < N := (e.1.2 μ).isLt
          have h := zmod_neg_sub_val (N := N) (a := (e.1.2 μ).val) (k := 1) (by omega) (by omega)
          norm_num at h; change N ≤ (-((e.1.2 μ).val : ZMod (2 * N)) - 1).val; rw [h]; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    have hDiff : bdAdj ℝ (isoL N) 1 (B - spinWaveField2 (isoL N) SR) = 0 := by rw [map_sub, hBAdj, hAdjSR, sub_self]
    have hOrth : bDot ℝ (spinWaveField2 (isoL N) SR) (B - spinWaveField2 (isoL N) SR) = 0 := by
      change bDot ℝ (bd ℝ (isoL N) 1 _) (B - spinWaveField2 (isoL N) SR) = 0
      rw [bDot_bd_eq_bdAdj, hDiff]; unfold bDot; simp
    have hPyth : bDot ℝ B B = bDot ℝ (spinWaveField2 (isoL N) SR) (spinWaveField2 (isoL N) SR) +
        bDot ℝ (B - spinWaveField2 (isoL N) SR) (B - spinWaveField2 (isoL N) SR) := by
      conv_lhs => rw [show B = spinWaveField2 (isoL N) SR + (B - spinWaveField2 (isoL N) SR) by abel]
      rw [bDot_add_left, bDot_add_right, bDot_add_right, hOrth,
        bDot_comm ℝ (B - spinWaveField2 (isoL N) SR) (spinWaveField2 (isoL N) SR), hOrth]; ring
    have hBnorm : bDot ℝ B B ≤ 16 * torusCoulombSum N J.1 := by
      rw [← hB₀Dot]; exact bDot_restrict_fold2_le N hN B₀
    linarith [bDot_nonneg (B - spinWaveField2 (isoL N) SR)]

/-- **Finite-Box General-Loop Large-`β` Coulomb Lower Bound:**
For every `lo : SiteZ4`, `N ≥ 2`, `β ≥ 170`, and `J : ClosedCurrentZ4` supported in `[lo, lo + isoL N)`:
`Real.exp (-(16 * (1 / (2 * β) + 1)) * torusCoulombSum N J.1) ≤ u1CurrentBoxExpect lo (isoL N) J.1 β`. -/
theorem u1CurrentBoxExpect_coulomb_lower_bound (lo : SiteZ4) {N : ℕ} (hN : 2 ≤ N)
    {J : ClosedCurrentZ4} (hIn : CurrentInBoxU1 lo (isoL N) J.1) {β : ℝ} (hβ : 170 ≤ β) :
    Real.exp (-(16 * (1 / (2 * β) + 1)) * torusCoulombSum N J.1) ≤
      u1CurrentBoxExpect lo (isoL N) J.1 β := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨S, hS⟩ := exists_box_surface_of_currentInBox hIn
  have hSpinLe := (box_spinWaveEnergy_sandwich lo hN hIn hS).2
  unfold u1CurrentBoxExpect; rw [if_pos hIn, ← hS]
  have hLo := boxVillain_coulomb_lower_bound hN hβ 1 S
  refine le_trans (Real.exp_le_exp.mpr ?_) hLo
  have hCoeff : 0 ≤ 1 / (2 * β) + 1 := by positivity
  nlinarith

/-- **Finite-Box Universal Free-Photon (Spin-Wave) Upper Bound (`∀ β > 0`):**
For every `lo : SiteZ4`, `N ≥ 2`, `β > 0`, and `J : ClosedCurrentZ4` supported in `[lo, lo + isoL N)`:
`u1CurrentBoxExpect lo (isoL N) J.1 β ≤ Real.exp (-(1 / (2 * β)) * torusCoulombSum N J.1)`. -/
theorem u1CurrentBoxExpect_le_exp_neg_torusCoulombSum (lo : SiteZ4) {N : ℕ} (hN : 2 ≤ N)
    {J : ClosedCurrentZ4} (hIn : CurrentInBoxU1 lo (isoL N) J.1) {β : ℝ} (hβ : 0 < β) :
    u1CurrentBoxExpect lo (isoL N) J.1 β ≤ Real.exp (-(1 / (2 * β)) * torusCoulombSum N J.1) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨S, hS⟩ := exists_box_surface_of_currentInBox hIn
  have hSpinGe := (box_spinWaveEnergy_sandwich lo hN hIn hS).1
  unfold u1CurrentBoxExpect; rw [if_pos hIn, ← hS]
  have hFac := congrArg Complex.re (boxVillainWilsonExpect_eq_spinWave_mul_monopole (isoL N) hβ 1 S)
  rw [← Complex.ofReal_mul, Complex.ofReal_re, Int.cast_one, one_pow] at hFac; rw [hFac]
  calc Real.exp (-(1 / (2 * β)) * bDot ℝ (spinWaveField2 (isoL N) (fun p => (S p : ℝ)))
          (spinWaveField2 (isoL N) (fun p => (S p : ℝ)))) * monopoleExpect (isoL N) β 1 S
      ≤ Real.exp (-(1 / (2 * β)) * bDot ℝ (spinWaveField2 (isoL N) (fun p => (S p : ℝ)))
          (spinWaveField2 (isoL N) (fun p => (S p : ℝ)))) :=
        mul_le_of_le_one_right (Real.exp_pos _).le (monopoleExpect_le_one (isoL N) hβ 1 S)
    _ ≤ Real.exp (-(1 / (2 * β)) * torusCoulombSum N J.1) :=
        Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) < 1 / (2 * β) by positivity])

/-! ### 2. Infinite-Volume General-Loop Coulomb-Energy Bounds & Rectangular Comparison -/

/-- **Infinite-Volume Universal Free-Photon (Spin-Wave) Coulomb-Energy Upper Bound (`∀ β > 0`):**
For EVERY `β > 0` and EVERY finite closed integer 1-current `J : ClosedCurrentZ4`,
`u1BulkWilson β J ≤ Real.exp (-(1 / (2 * β)) * coulombEnergy4D J)`. -/
theorem u1BulkWilson_le_exp_neg_coulombEnergy {β : ℝ} (hβ : 0 < β) (J : ClosedCurrentZ4) :
    u1BulkWilson β J ≤ Real.exp (-(1 / (2 * β)) * coulombEnergy4D J) := by
  obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_current J.1
  have hSeqN : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  have hLimRhs : Tendsto (fun n : ℕ => Real.exp (-(1 / (2 * β)) * torusCoulombSum (2 * n + 1) J.1))
      atTop (𝓝 (Real.exp (-(1 / (2 * β)) * coulombEnergy4D J))) :=
    (Real.continuous_exp.tendsto _).comp (((tendsto_torusCoulombSum_coulombEnergy4D J).comp hSeqN).const_mul _)
  refine le_of_tendsto_of_tendsto (tendsto_u1CurrentBoxExpect_centeredBox J hβ) hLimRhs ?_
  filter_upwards [isExhaustionU1_centeredBox lo₀ L₀, eventually_ge_atTop 1] with n hLe hn1
  exact u1CurrentBoxExpect_le_exp_neg_torusCoulombSum (centeredBoxLo n) (N := 2 * n + 1) (by omega)
    (currentInBoxU1_mono hLe hIn₀) hβ

/-- **Infinite-Volume General-Loop Large-`β` Coulomb-Energy Lower Bound for 4D Compact `U(1)` Villain:**
For EVERY `β ≥ 170` and EVERY finite closed integer 1-current `J : ClosedCurrentZ4` (arbitrary
non-planar, multi-component, multi-charge loops),
`Real.exp (-(16 * (1 / (2 * β) + 1)) * coulombEnergy4D J) ≤ u1BulkWilson β J ≤ 1`. -/
theorem u1BulkWilson_general_coulomb_lower_bound {β : ℝ} (hβ : 170 ≤ β) (J : ClosedCurrentZ4) :
    Real.exp (-(16 * (1 / (2 * β) + 1)) * coulombEnergy4D J) ≤ u1BulkWilson β J ∧
    u1BulkWilson β J ≤ 1 := by
  have hβPos : 0 < β := by linarith
  refine ⟨?_, (u1BulkWilson_bounds J hβPos).2⟩
  obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_current J.1
  have hSeqN : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  have hLimTorus : Tendsto (fun n : ℕ => torusCoulombSum (2 * n + 1) J.1) atTop (𝓝 (coulombEnergy4D J)) :=
    (tendsto_torusCoulombSum_coulombEnergy4D J).comp hSeqN
  have hLimLhs : Tendsto (fun n : ℕ => Real.exp (-(16 * (1 / (2 * β) + 1)) * torusCoulombSum (2 * n + 1) J.1))
      atTop (𝓝 (Real.exp (-(16 * (1 / (2 * β) + 1)) * coulombEnergy4D J))) :=
    (Real.continuous_exp.tendsto _).comp (hLimTorus.const_mul _)
  refine le_of_tendsto_of_tendsto hLimLhs (tendsto_u1CurrentBoxExpect_centeredBox J hβPos) ?_
  filter_upwards [isExhaustionU1_centeredBox lo₀ L₀, eventually_ge_atTop 1] with n hLe hn1
  exact u1CurrentBoxExpect_coulomb_lower_bound (centeredBoxLo n) (N := 2 * n + 1) (by omega)
    (currentInBoxU1_mono hLe hIn₀) hβ

/-- **Exact Rectangular Coulomb-Energy Bound:**
For every base site `v₀`, integer charge `q`, and rectangle sides `1 ≤ R, T`:
`coulombEnergy4D (rectCurrentZ4 v₀ q R T) ≤ (27 / 4) * q² * (2R + 2T)`. -/
theorem coulombEnergy4D_rectCurrentZ4_le (v₀ : SiteZ4) (q : ℤ) {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) :
    coulombEnergy4D (rectCurrentZ4 v₀ q R T) ≤ (27 / 4 : ℝ) * (q : ℝ) ^ 2 * (2 * (R : ℝ) + 2 * (T : ℝ)) := by
  have hScale : rectCurrentZ4 v₀ q R T = q • rectCurrentZ4 v₀ 1 R T := by
    unfold rectCurrentZ4; rw [one_smul]
  rw [hScale, coulombEnergy4D_zsmul,
    show (27 / 4 : ℝ) * (q : ℝ) ^ 2 * (2 * (R : ℝ) + 2 * (T : ℝ)) =
      (q : ℝ) ^ 2 * ((27 / 4 : ℝ) * (2 * (R : ℝ) + 2 * (T : ℝ))) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (q : ℝ))
  refine le_of_tendsto (tendsto_torusCoulombSum_coulombEnergy4D (rectCurrentZ4 v₀ 1 R T)) ?_
  filter_upwards [eventually_ge_atTop (max R T + 2)] with N hN
  have : NeZero (2 * N) := ⟨by omega⟩
  have hIn : CurrentInBoxU1 v₀ (isoL N) (rectCurrentZ4 v₀ 1 R T).1 := fun e he => by
    have hne := Finsupp.mem_support_iff.mp he; rw [rectCurrentZ4_apply v₀ 1 R T hR hT] at hne
    by_cases he0 : e.1 = 0
    · rw [if_pos he0] at hne; split_ifs at hne <;> (try (simp at hne)) <;>
        (intro ρ; fin_cases ρ <;> simp [he0, isoL] <;> omega)
    · rw [if_neg he0] at hne; by_cases he3 : e.1 = 3
      · rw [if_pos he3] at hne; split_ifs at hne <;> (try (simp at hne)) <;>
          (intro ρ; fin_cases ρ <;> simp [he3, isoL] <;> omega)
      · rw [if_neg he3] at hne; simp at hne
  have hEqCur : torusCurrentOfBox N (restrictCurrentToBox v₀ (isoL N) (rectCurrentZ4 v₀ 1 R T).1) =
      rectLoopCurrent (2 * N) R T := by
    ext ⟨I, x⟩
    obtain ⟨μ, rfl⟩ : ∃ μ : Fin 4, I = dir1 μ := ⟨dir1Equiv.symm I, (dir1Equiv.apply_symm_apply I).symm⟩
    unfold torusCurrentOfBox torusCurrentOfBoxR rectLoopCurrent
    by_cases hC : (∀ ν : Fin 4, (x ν).val < N) ∧ ∀ ρ ∈ (dir1 μ).1, (x ρ).val + 1 < N
    · rw [dif_pos hC]
      simp only [restrictCurrentToBox, embedBoxCell1]
      rw [rectCurrentZ4_apply v₀ 1 R T hR hT]
      have hZ0 : ∀ ν : Fin 4, (x ν = 0) ↔ (x ν).val = 0 := fun ν => (ZMod.val_eq_zero (x ν)).symm
      have hZNat : ∀ (ν : Fin 4) (k : ℕ), k < N → (x ν = (k : ZMod (2 * N)) ↔ (x ν).val = k) := fun ν k hk =>
        ⟨fun h => by rw [h]; exact ZMod.val_natCast_of_lt (by dsimp only [isoL]; omega),
         fun h => by
            have h' : ((x ν : ZMod (2 * N)).val : ZMod (2 * N)) = (k : ZMod (2 * N)) := congrArg Nat.cast h
            simpa [ZMod.natCast_zmod_val] using h'⟩
      have hDirEq : ∀ a b : Fin 4, dir1 a = dir1 b ↔ a = b := fun a b => dir1Equiv.injective.eq_iff
      have hEmb0 : ∀ a : Fin 4, dir1Equiv.symm (dir1 a) = a := fun a => dir1Equiv.symm_apply_apply a
      dsimp only
      rw [hEmb0]
      simp only [hDirEq]
      fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
          hZ0, hZNat 3 T (by omega), hZNat 0 R (by omega)] <;>
        (try split_ifs) <;> (try (push_cast; norm_num)) <;> omega
    · rw [dif_neg hC]; symm
      have hOut : (∃ ν : Fin 4, N ≤ (x ν).val) ∨ N ≤ (x μ).val + 1 := by
        by_contra hNo; push Not at hNo
        exact hC ⟨hNo.1, fun ρ hρ => by rw [show ρ = μ by simpa [dir1] using hρ]; exact hNo.2⟩
      have hNotSmall : ∀ (ν : Fin 4) (k : ℕ), k < N → N ≤ (x ν).val → x ν ≠ (k : ZMod (2 * N)) := fun ν k hk hGe h0 => by
        have hv : (x ν).val = k := by rw [h0]; exact ZMod.val_natCast_of_lt (by dsimp only [isoL]; omega)
        omega
      have hNot0 : ∀ ν : Fin 4, N ≤ (x ν).val → x ν ≠ 0 := fun ν hGe => by simpa using hNotSmall ν 0 (by omega) hGe
      rcases hOut with ⟨ν, hGe⟩ | hGe
      · have hNot0' := hNot0 ν hGe
        have hNotR' := hNotSmall ν R (by omega) hGe
        have hNotT' := hNotSmall ν T (by omega) hGe
        fin_cases μ <;> fin_cases ν <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hGe hNot0' hNotR' hNotT' ⊢ <;>
          simp [dir1, hNot0', hNotR', hNotT'] <;> split_ifs <;> (try rfl) <;> omega
      · fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hGe ⊢ <;>
          simp [dir1] <;> split_ifs <;> (try rfl) <;> omega
  have hEqGreen : torusCoulombSum N (rectCurrentZ4 v₀ 1 R T).1 =
      spinWaveGreenForm (isoL (2 * N)) (rectLoopCurrentZM (2 * N) R T hR (by omega) hT (by omega)) := by
    rw [spinWaveGreenForm_eq_fourier (2 * N) (by omega)]
    unfold torusCoulombSum; rw [dif_neg (by omega : N ≠ 0)]
    push_cast; congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun μ _ => by
      change ‖currentFourier (rectCurrentZ4 v₀ 1 R T).1 μ _‖ ^ 2 / lapEig (2 * N) p =
        ‖fourierCoeff1 (2 * N) (rectLoopCurrent (2 * N) R T) μ p‖ ^ 2 / lapEig (2 * N) p
      rw [← hEqCur, norm_fourierCoeff1_torusCurrentOfBox v₀ (by omega) hIn μ p]
  rw [hEqGreen]
  exact (spinWave_rect_perimeter_law (2 * N) R T (by omega) hR (by omega) hT (by omega) zero_lt_one 1).1

/-- **Comparison with Rectangular `U1Deconfinement` Perimeter Law:**
Specializing `u1BulkWilson_general_coulomb_lower_bound` to `rectCurrentZ4 v₀ q R T` recovers
the exact `108 = 16 * (27/4)` perimeter constant of `U1Deconfinement.u1BulkWilson_rect_perimeter_law`. -/
theorem u1BulkWilson_general_coulomb_lower_bound_rect (v₀ : SiteZ4) (q : ℤ)
    {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) {β : ℝ} (hβ : 170 ≤ β) :
    Real.exp (-((1 / (2 * β) + 1) * (q : ℝ) ^ 2 * 108 * (2 * (R : ℝ) + 2 * (T : ℝ)))) ≤
      u1BulkWilson β (rectCurrentZ4 v₀ q R T) ∧
    u1BulkWilson β (rectCurrentZ4 v₀ q R T) ≤ 1 := by
  obtain ⟨hLo, hHi⟩ := u1BulkWilson_general_coulomb_lower_bound hβ (rectCurrentZ4 v₀ q R T)
  refine ⟨le_trans (Real.exp_le_exp.mpr ?_) hLo, hHi⟩
  have hE := coulombEnergy4D_rectCurrentZ4_le v₀ q hR hT
  have hC : 0 ≤ 1 / (2 * β) + 1 := by positivity
  nlinarith

end
end SymmetryPhysics.LatticeGauge.GeneralLoopBounds
