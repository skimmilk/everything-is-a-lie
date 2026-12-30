/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.U1BoxSpinWaveCrossTerms
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.U1GeneralCoulombBound

/-!
# Exact Infinite-Volume Spin-Wave Energy Limit on Centered Boxes `Λ_{2n+1}`

Eliminates the `16×` half-integer reflection folding factor from the finite-box spin-wave energy
`boxSpinWaveEnergy (centeredBoxLo n) (2 * n + 1) J.1` for EVERY fixed finitely supported closed
integer 1-current `J : ClosedCurrentZ4`:

1. `bDot_restrict_fold2_le_sum_reflect`: refines the 16-fold method-of-images inequality to
   `‖restrictBox2 N (fold2 N B₀)‖₂² ≤ ∑_{g : Fin 4 → Bool} ⟨B₀, R_g B₀⟩`.
2. `boxSpinWaveEnergy_centered_sandwich`: on centered boxes `Λ_{2n+1}`,
   `torusCoulombSum (2n+1) J.1 ≤ boxSpinWaveEnergy (centeredBoxLo n) (2n+1) J.1 ≤
     torusCoulombSum (2n+1) J.1 + ∑_{g ≠ false} Re(oscCrossSum n g J.1)`.
3. `tendsto_boxSpinWaveEnergy_centeredBox`: by `tendsto_oscCrossSum_zero` and
   `tendsto_torusCoulombSum_coulombEnergy4D`,
   `Tendsto (fun n => boxSpinWaveEnergy (centeredBoxLo n) (2 * n + 1) J.1) atTop (𝓝 (coulombEnergy4D J))`.
-/

open scoped Real BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds

noncomputable section

/-- Free-boundary box spin-wave quadratic energy `‖B_J‖₂²` of a current `J` on `[lo, lo + isoL N)`. -/
def boxSpinWaveEnergy (lo : SiteZ4) (N : ℕ) [NeZero N] (J : CurrentZ4) : ℝ :=
  let Jb := restrictCurrentToBox lo (isoL N) J
  let rhs : Free1 (isoL N) :=
    ⟨WithLp.toLp 2 (fun e => if isTreeEdge e then 0 else (Jb e : ℝ)), fun e he => by simp [he]⟩
  let A := (symmPosDefInv (freeOp1_isSymmetric (isoL N)) (fun _ h => freeOp1_posDef (isoL N) h) rhs).1.ofLp
  bDot ℝ (bd ℝ (isoL N) 1 A) (bd ℝ (isoL N) 1 A)

lemma boxSpinWaveEnergy_eq_bDot_spinWaveField2 (lo : SiteZ4) (N : ℕ) [NeZero N] (J : CurrentZ4)
    {S : BCochain ℤ (isoL N) 2} (hS : bdAdj ℤ (isoL N) 1 S = restrictCurrentToBox lo (isoL N) J) :
    boxSpinWaveEnergy lo N J =
      bDot ℝ (spinWaveField2 (isoL N) (fun p => (S p : ℝ)))
        (spinWaveField2 (isoL N) (fun p => (S p : ℝ))) := by
  have hAdj : bdAdj ℝ (isoL N) 1 (fun p => (S p : ℝ)) = fun e => (restrictCurrentToBox lo (isoL N) J e : ℝ) := by
    ext e; rw [← hS]; simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_; split_ifs <;> push_cast <;> ring
  have hRhs : (⟨WithLp.toLp 2 (fun e => if isTreeEdge e then 0 else (restrictCurrentToBox lo (isoL N) J e : ℝ)),
      fun e he => by simp [he]⟩ : Free1 (isoL N)) =
      ⟨WithLp.toLp 2 (fun e => if isTreeEdge e then 0 else bdAdj ℝ (isoL N) 1 (fun p => (S p : ℝ)) e),
      fun e he => by simp [he]⟩ := by
    ext e; simp [hAdj]
  unfold boxSpinWaveEnergy spinWaveField2
  dsimp only
  rw [hRhs]

lemma cochainDot_reflectCochain_bilin (N : ℕ) [NeZero (2 * N)] (g : Fin 4 → Bool) {k : ℕ}
    (α β : SCochain ℝ (isoL (2 * N)) k) :
    cochainDot ℝ (reflectCochain N g α) (reflectCochain N g β) = cochainDot ℝ α β := by
  unfold cochainDot reflectCochain
  have hPt : ∀ c : Cell (isoL (2 * N)) k,
      (reflectSign g c.1.1 * α (reflectCell N g c)) * (reflectSign g c.1.1 * β (reflectCell N g c)) =
      α (reflectCell N g c) * β (reflectCell N g c) := fun c => by
    have hs := reflectSign_sq g c.1.1
    linear_combination (α (reflectCell N g c) * β (reflectCell N g c)) * hs
  simp_rw [hPt]
  exact Fintype.sum_equiv (reflectCellEquiv N g k) _ _ fun _ => rfl

lemma cochainDot_fold2_eq (N : ℕ) [NeZero (2 * N)] (B₀ : SCochain ℝ (isoL (2 * N)) 2) :
    cochainDot ℝ (fold2 N B₀) (fold2 N B₀) =
      16 * ∑ k : Fin 4 → Bool, cochainDot ℝ B₀ (reflectCochain N k B₀) := by
  have hExpand : cochainDot ℝ (fold2 N B₀) (fold2 N B₀) =
      ∑ g : Fin 4 → Bool, ∑ h : Fin 4 → Bool,
        cochainDot ℝ (reflectCochain N g B₀) (reflectCochain N h B₀) := by
    unfold cochainDot fold2
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
  rw [hExpand]
  have hEach : ∀ g : Fin 4 → Bool,
      (∑ h : Fin 4 → Bool, cochainDot ℝ (reflectCochain N g B₀) (reflectCochain N h B₀)) =
      ∑ k : Fin 4 → Bool, cochainDot ℝ B₀ (reflectCochain N k B₀) := fun g => by
    let eqv : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
      { toFun := fun h μ => xor (g μ) (h μ)
        invFun := fun k μ => xor (g μ) (k μ)
        left_inv := fun h => funext fun μ => by dsimp only; cases g μ <;> cases h μ <;> rfl
        right_inv := fun k => funext fun μ => by dsimp only; cases g μ <;> cases k μ <;> rfl }
    refine Fintype.sum_equiv eqv _ _ fun h => ?_
    have hComp : reflectCochain N g (reflectCochain N (eqv h) B₀) = reflectCochain N h B₀ := by
      rw [reflectCochain_comp]
      congr 1; funext μ; change xor (g μ) (xor (g μ) (h μ)) = h μ; cases g μ <;> cases h μ <;> rfl
    rw [← hComp, cochainDot_reflectCochain_bilin]
  simp_rw [hEach, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show (Fintype.card (Fin 4 → Bool) : ℝ) = 16 by norm_cast]

/-- Exact 16-orthant refinement of `bDot_restrict_fold2_le`:
`‖restrictBox2 N (fold2 N B₀)‖₂² ≤ ∑_{g : Fin 4 → Bool} ⟨B₀, R_g B₀⟩`. -/
lemma bDot_restrict_fold2_le_sum_reflect (N : ℕ) [NeZero (2 * N)] (hN : 2 ≤ N)
    (B₀ : SCochain ℝ (isoL (2 * N)) 2) :
    bDot ℝ (restrictBox2 N (fold2 N B₀)) (restrictBox2 N (fold2 N B₀)) ≤
      ∑ g : Fin 4 → Bool, cochainDot ℝ B₀ (reflectCochain N g B₀) := by
  let f : (Fin 4 → Bool) × BoxCell (isoL N) 2 → Cell (isoL (2 * N)) 2 :=
    fun gp => reflectCell N gp.1 (embBoxCell N gp.2)
  have hfInj : Function.Injective f := by
    intro ⟨g₁, p₁⟩ ⟨g₂, p₂⟩ hEq
    have hDir : p₁.1.1 = p₂.1.1 := by simpa [f, reflectCell, embBoxCell] using congrArg Prod.fst hEq
    have hCoord : ∀ μ : Fin 4, g₁ μ = g₂ μ ∧ (p₁.1.2 μ).val = (p₂.1.2 μ).val := fun μ => by
      have hv := congrFun (congrArg Prod.snd hEq) μ; dsimp only [f, reflectCell, embBoxCell] at hv
      have hValLt : ∀ (p : BoxCell (isoL N) 2) (b : Bool),
          (if b then (if μ ∈ p.1.1.1 then -((p.1.2 μ).val : ZMod (2 * N)) - 2 else -((p.1.2 μ).val : ZMod (2 * N)) - 1)
            else ((p.1.2 μ).val : ZMod (2 * N))).val < N ↔ b = false := fun p b => by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, iff_true]
          have hP : (p.1.2 μ).val < N := (p.1.2 μ).isLt; rw [ZMod.val_natCast_of_lt (by omega)]; exact hP
        · simp only [↓reduceIte, Bool.true_eq_false, iff_false, not_lt]
          by_cases hμ : μ ∈ p.1.1.1
          · rw [if_pos hμ]; have hValid : (p.1.2 μ).val + 1 < N := p.2 μ hμ
            have h := zmod_neg_sub_val (N := N) (a := (p.1.2 μ).val) (k := 2) (by omega) (by omega)
            norm_num at h; change N ≤ (-((p.1.2 μ).val : ZMod (2 * N)) - 2).val; rw [h]; omega
          · rw [if_neg hμ]; have hLt : (p.1.2 μ).val < N := (p.1.2 μ).isLt
            have h := zmod_neg_sub_val (N := N) (a := (p.1.2 μ).val) (k := 1) (by omega) (by omega)
            norm_num at h; change N ≤ (-((p.1.2 μ).val : ZMod (2 * N)) - 1).val; rw [h]; omega
      have hB : g₁ μ = g₂ μ := by
        have h1 := hValLt p₁ (g₁ μ); have h2 := hValLt p₂ (g₂ μ); rw [hv] at h1
        have hIff := h1.symm.trans h2; cases hg1 : g₁ μ <;> cases hg2 : g₂ μ <;> simp_all
      refine ⟨hB, ?_⟩; simp only [hB] at hv
      have hLt1 : (p₁.1.2 μ).val < N := (p₁.1.2 μ).isLt; have hLt2 : (p₂.1.2 μ).val < N := (p₂.1.2 μ).isLt
      cases hg2 : g₂ μ <;> simp only [hg2, Bool.false_eq_true, ↓reduceIte] at hv
      · have hV := congrArg ZMod.val hv
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hV
      · have hDirM : (μ ∈ p₁.1.1.1) ↔ (μ ∈ p₂.1.1.1) := by rw [hDir]
        by_cases hμ : μ ∈ p₂.1.1.1
        · rw [if_pos (hDirM.mpr hμ), if_pos hμ] at hv
          have hv' : ((p₁.1.2 μ).val : ZMod (2 * N)) = ((p₂.1.2 μ).val : ZMod (2 * N)) := by linear_combination -hv
          have hV := congrArg ZMod.val hv'
          rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hV
        · rw [if_neg (mt hDirM.mp hμ), if_neg hμ] at hv
          have hv' : ((p₁.1.2 μ).val : ZMod (2 * N)) = ((p₂.1.2 μ).val : ZMod (2 * N)) := by linear_combination -hv
          have hV := congrArg ZMod.val hv'
          rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hV
    exact Prod.ext (funext fun μ => (hCoord μ).1) (boxCell_ext (congrArg Subtype.val hDir) fun μ => (hCoord μ).2)
  have h16 : 16 * bDot ℝ (restrictBox2 N (fold2 N B₀)) (restrictBox2 N (fold2 N B₀)) ≤
      cochainDot ℝ (fold2 N B₀) (fold2 N B₀) := by
    have hSumImg : ∑ gp : (Fin 4 → Bool) × BoxCell (isoL N) 2, (fold2 N B₀ (f gp)) ^ 2 ≤
        cochainDot ℝ (fold2 N B₀) (fold2 N B₀) := by
      unfold cochainDot
      rw [show (∑ c : Cell (isoL (2 * N)) 2, fold2 N B₀ c * fold2 N B₀ c) =
          ∑ c : Cell (isoL (2 * N)) 2, (fold2 N B₀ c) ^ 2 from Finset.sum_congr rfl fun _ _ => (sq _).symm,
        ← Finset.sum_image (s := Finset.univ) (f := fun c => (fold2 N B₀ c) ^ 2) (g := f) (fun _ _ _ _ h => hfInj h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have hConst : ∀ gp : (Fin 4 → Bool) × BoxCell (isoL N) 2,
        (fold2 N B₀ (f gp)) ^ 2 = (restrictBox2 N (fold2 N B₀) gp.2) ^ 2 := fun ⟨g, p⟩ => by
      have hInv := congrFun (reflectCochain_fold2 N g B₀) (embBoxCell N p)
      unfold reflectCochain at hInv
      have hs := reflectSign_sq g (embBoxCell N p).1.1
      change (fold2 N B₀ (reflectCell N g (embBoxCell N p))) ^ 2 = (fold2 N B₀ (embBoxCell N p)) ^ 2
      rw [← hInv]; linear_combination -(fold2 N B₀ (reflectCell N g (embBoxCell N p))) ^ 2 * hs
    rw [Fintype.sum_prod_type] at hSumImg; simp_rw [hConst] at hSumImg
    have hCardG : Fintype.card (Fin 4 → Bool) = 16 := by decide
    simp only [Finset.sum_const, Finset.card_univ, hCardG, nsmul_eq_mul, Nat.cast_ofNat] at hSumImg
    rwa [← bDot_self_eq_sum_sq] at hSumImg
  rw [cochainDot_fold2_eq N B₀] at h16; linarith

/-- Two-sided centered-box spin-wave energy sandwich:
`torusCoulombSum (2n+1) J.1 ≤ boxSpinWaveEnergy (centeredBoxLo n) (2n+1) J.1 ≤
  torusCoulombSum (2n+1) J.1 + ∑_{g ≠ false} Re(oscCrossSum n g J.1)`. -/
theorem boxSpinWaveEnergy_centered_sandwich {n : ℕ} (hn : 1 ≤ n) {J : ClosedCurrentZ4}
    (hIn : CurrentInBoxU1 (centeredBoxLo n) (isoL (2 * n + 1)) J.1) :
    torusCoulombSum (2 * n + 1) J.1 ≤ boxSpinWaveEnergy (centeredBoxLo n) (2 * n + 1) J.1 ∧
    boxSpinWaveEnergy (centeredBoxLo n) (2 * n + 1) J.1 ≤
      torusCoulombSum (2 * n + 1) J.1 +
        ∑ g ∈ (Finset.univ : Finset (Fin 4 → Bool)).erase (fun _ => false), (oscCrossSum n g J.1).re := by
  set N := 2 * n + 1 with hNdef
  have : NeZero N := ⟨by omega⟩; have : NeZero (2 * N) := ⟨by omega⟩
  obtain ⟨S, hS⟩ := exists_box_surface_of_currentInBox hIn
  rw [boxSpinWaveEnergy_eq_bDot_spinWaveField2 (centeredBoxLo n) N J.1 hS]
  let Jb := restrictCurrentToBox (centeredBoxLo n) (isoL N) J.1
  let Jt := torusCurrentOfBox N Jb
  let Jzm : ZeroMean1 (isoL (2 * N)) := ⟨WithLp.toLp 2 Jt, fun μ => by
    have hJtEq : Jt = torusCurrentOfBox N (bdAdj ℤ (isoL N) 1 S) := by dsimp only [Jt, Jb]; rw [hS]
    rw [hJtEq]; exact torusCurrentOfBox_zeroMean (by omega) S μ⟩
  obtain ⟨Φ, hΦ⟩ := exists_spinWave_solve (isoL (2 * N)) Jzm
  let B₀ : SCochain ℝ (isoL (2 * N)) 2 := sd ℝ (isoL (2 * N)) 1 Φ.1.ofLp
  have hAdjJ : sdAdj ℝ (isoL (2 * N)) 0 Jzm.1.ofLp = 0 := by
    change sdAdj ℝ (isoL (2 * N)) 0 Jt = 0
    have hJtEq : Jt = sdAdj ℝ (isoL (2 * N)) 1 (torusSurfaceOfBox N S) := by
      dsimp only [Jt, Jb]; rw [sdAdj_torusSurfaceOfBox (by omega) S, hS]
    rw [hJtEq]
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
      rw [show Jzm.1.ofLp = Jt from rfl, norm_fourierCoeff1_torusCurrentOfBox (centeredBoxLo n) (by omega) hIn μ p]
  let SR : BCochain ℝ (isoL N) 2 := fun p => (S p : ℝ)
  have hAdjSR : bdAdj ℝ (isoL N) 1 (spinWaveField2 (isoL N) SR) = (fun e => (Jb e : ℝ)) := by
    rw [bdAdj_spinWaveField2 (isoL N) SR]; ext e; dsimp only [Jb]; rw [← hS]
    simp only [SR, bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_; split_ifs <;> push_cast <;> ring
  constructor
  · let B_ext : SCochain ℝ (isoL (2 * N)) 2 := torusForm2OfBox N (spinWaveField2 (isoL N) SR)
    have hAdjExt : sdAdj ℝ (isoL (2 * N)) 1 B_ext = Jt := by rw [sdAdj_torusForm2OfBox (by omega), hAdjSR]; rfl
    have hOrth : cochainDot ℝ B₀ (B_ext - B₀) = 0 := by
      dsimp only [B₀]; rw [cochainDot_sd_eq_sdAdj, map_sub, hAdjExt, hAdjB₀, sub_self]; unfold cochainDot; simp
    have hPyth : cochainDot ℝ B_ext B_ext = cochainDot ℝ B₀ B₀ + cochainDot ℝ (B_ext - B₀) (B_ext - B₀) := by
      conv_lhs => rw [show B_ext = B₀ + (B_ext - B₀) by abel]
      unfold cochainDot
      have hExp : ∀ c, (B₀ + (B_ext - B₀)) c * (B₀ + (B_ext - B₀)) c =
          B₀ c * B₀ c + 2 * (B₀ c * (B_ext - B₀) c) + (B_ext - B₀) c * (B_ext - B₀) c := fun c => by
        simp only [Pi.add_apply]; ring
      simp_rw [hExp, Finset.sum_add_distrib, ← Finset.mul_sum, show ∑ c, B₀ c * (B_ext - B₀) c = 0 from hOrth]; ring
    rw [← hB₀Dot, ← cochainDot_torusForm2OfBox (by omega : 1 ≤ N)]
    change cochainDot ℝ B₀ B₀ ≤ cochainDot ℝ B_ext B_ext
    have hNonneg : 0 ≤ cochainDot ℝ (B_ext - B₀) (B_ext - B₀) :=
      Finset.sum_nonneg fun c _ => mul_self_nonneg ((B_ext - B₀) c)
    linarith [hPyth, hNonneg]
  · let B : BCochain ℝ (isoL N) 2 := restrictBox2 N (fold2 N B₀)
    have hBAdj : bdAdj ℝ (isoL N) 1 B = (fun e => (Jb e : ℝ)) := by
      ext e; rw [bdAdj_restrict_fold2 N (by omega) B₀ e]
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
        · rw [if_pos hm]; dsimp only [embBoxCell]; have hValid : (e.1.2 μ).val + 1 < N := e.2 μ hm
          have h := zmod_neg_sub_val (N := N) (a := (e.1.2 μ).val) (k := 2) (by omega) (by omega)
          norm_num at h; change N ≤ (-((e.1.2 μ).val : ZMod (2 * N)) - 2).val; rw [h]; omega
        · rw [if_neg hm]; dsimp only [embBoxCell]; have hLt : (e.1.2 μ).val < N := (e.1.2 μ).isLt
          have h := zmod_neg_sub_val (N := N) (a := (e.1.2 μ).val) (k := 1) (by omega) (by omega)
          norm_num at h; change N ≤ (-((e.1.2 μ).val : ZMod (2 * N)) - 1).val; rw [h]; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    have hPythBox : bDot ℝ (spinWaveField2 (isoL N) SR) (spinWaveField2 (isoL N) SR) ≤ bDot ℝ B B := by
      have hDiff : bdAdj ℝ (isoL N) 1 (B - spinWaveField2 (isoL N) SR) = 0 := by rw [map_sub, hBAdj, hAdjSR, sub_self]
      have hOrth : bDot ℝ (spinWaveField2 (isoL N) SR) (B - spinWaveField2 (isoL N) SR) = 0 := by
        change bDot ℝ (bd ℝ (isoL N) 1 _) (B - spinWaveField2 (isoL N) SR) = 0
        rw [bDot_bd_eq_bdAdj, hDiff]; unfold bDot; simp
      have hP : bDot ℝ B B = bDot ℝ (spinWaveField2 (isoL N) SR) (spinWaveField2 (isoL N) SR) +
          bDot ℝ (B - spinWaveField2 (isoL N) SR) (B - spinWaveField2 (isoL N) SR) := by
        conv_lhs => rw [show B = spinWaveField2 (isoL N) SR + (B - spinWaveField2 (isoL N) SR) by abel]
        rw [bDot_add_left, bDot_add_right, bDot_add_right, hOrth,
          bDot_comm ℝ (B - spinWaveField2 (isoL N) SR) (spinWaveField2 (isoL N) SR), hOrth]; ring
      linarith [bDot_nonneg (B - spinWaveField2 (isoL N) SR)]
    have hCrossEq : ∀ g : Fin 4 → Bool, g ≠ (fun _ => false) →
        cochainDot ℝ B₀ (reflectCochain N g B₀) = (oscCrossSum n g J.1).re := fun g _ => by
      have hDotΦ : cochainDot ℝ B₀ (reflectCochain N g B₀) = cochainDot ℝ Φ.1.ofLp (reflectCochain N g Jt) := by
        dsimp only [B₀]; rw [cochainDot_sd_eq_sdAdj, sdAdj_reflectCochain, hAdjB₀]
      have hC : ((cochainDot ℝ Φ.1.ofLp (reflectCochain N g Jt) : ℝ) : ℂ) = oscCrossSum n g J.1 := by
        rw [parseval_cochainDot (2 * N) Φ.1.ofLp (reflectCochain N g Jt)]
        have hLap : ∀ μ p, fourierCoeff1 (2 * N) Jt μ p = (lapEig (2 * N) p : ℂ) * fourierCoeff1 (2 * N) Φ.1.ofLp μ p := fun μ p => by
          rw [← fourierCoeff1_hodgeLap1 (2 * N) (by omega) Φ.1.ofLp μ p]; congr 1; exact hLapΦ.symm
        have hZeroRefl : ∀ μ, fourierCoeff1 (2 * N) (reflectCochain N g Jt) μ 0 = 0 := fun μ => by
          unfold fourierCoeff1; simp only [torusChar, Pi.zero_apply, ZMod.val_zero, zero_mul, Finset.sum_const_zero,
            Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, star_one, mul_one]
          let invY : Vertex (isoL (2 * N)) ≃ Vertex (isoL (2 * N)) :=
            { toFun := fun x => (reflectCell N g (edgeCell (isoL (2 * N)) μ x)).2
              invFun := fun y => (reflectCell N g (edgeCell (isoL (2 * N)) μ y)).2
              left_inv := fun x => funext fun ν => by dsimp only [edgeCell, reflectCell]; split_ifs <;> ring
              right_inv := fun y => funext fun ν => by dsimp only [edgeCell, reflectCell]; split_ifs <;> ring }
          have hTerm : ∀ i, reflectCochain N g Jt (edgeCell (isoL (2 * N)) μ i) =
              reflectSign g (dir1 μ).1 * Jt (edgeCell (isoL (2 * N)) μ (invY i)) := fun i => rfl
          rw [← Complex.ofReal_sum]
          simp_rw [hTerm]
          rw [Fintype.sum_equiv invY _ (fun y => reflectSign g (dir1 μ).1 * Jt (edgeCell (isoL (2 * N)) μ y)) (fun x => rfl),
            ← Finset.mul_sum, show ∑ y : Vertex (isoL (2 * N)), Jt (edgeCell (isoL (2 * N)) μ y) = 0 from Jzm.2 μ,
            mul_zero, Complex.ofReal_zero]
        unfold oscCrossSum; dsimp only
        rw [show (1 / ((2 * N : ℕ) : ℂ) ^ 4) = 1 / (2 * (N : ℂ)) ^ 4 by push_cast; ring]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp0 : p = 0
        · subst hp0
          have hL0 : ∑ μ : Fin 4, fourierCoeff1 (2 * N) Φ.1.ofLp μ 0 * star (fourierCoeff1 (2 * N) (reflectCochain N g Jt) μ 0) = 0 :=
            Finset.sum_eq_zero fun μ _ => by rw [hZeroRefl μ, star_zero, mul_zero]
          have hR0 : crossIntegrand4D J.1 g (fun ν => 2 * Real.pi * (((0 : Vertex (isoL (2 * N))) ν).val : ℝ) / (2 * N : ℝ)) = 0 := by
            unfold crossIntegrand4D; rw [if_pos (by simp [lapSymbol4D])]
          rw [hL0, hR0, mul_zero]
        · have hlp : 0 < lapEig (2 * N) p := lapEig_pos_of_ne_zero (2 * N) hp0
          have hLapEq : lapSymbol4D (fun ν => 2 * Real.pi * ((p ν).val : ℝ) / (2 * N : ℝ)) = lapEig (2 * N) p := by
            unfold lapSymbol4D lapEig; refine Finset.sum_congr rfl fun ν _ => ?_; congr 3; push_cast; ring
          unfold crossIntegrand4D; rw [hLapEq, if_neg hlp.ne', mul_div_assoc', Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun μ _ => ?_
          have hFΦ : fourierCoeff1 (2 * N) Φ.1.ofLp μ p = fourierCoeff1 (2 * N) Jt μ p / (lapEig (2 * N) p : ℂ) := by
            rw [hLap μ p, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hlp.ne')]
          rw [hFΦ, div_mul_eq_mul_div, fourier_mul_star_reflect_centered n hIn g μ p]
      rw [hDotΦ, ← Complex.ofReal_re (cochainDot ℝ Φ.1.ofLp (reflectCochain N g Jt)), hC]
    have hIdRefl : cochainDot ℝ B₀ (reflectCochain N (fun _ => false) B₀) = torusCoulombSum N J.1 := by
      have hId : reflectCochain N (fun _ => false) B₀ = B₀ := by ext p; unfold reflectCochain reflectSign reflectCell; simp
      rw [hId, hB₀Dot]
    have hSumEq : ∑ g : Fin 4 → Bool, cochainDot ℝ B₀ (reflectCochain N g B₀) =
        torusCoulombSum N J.1 + ∑ g ∈ (Finset.univ : Finset (Fin 4 → Bool)).erase (fun _ => false), (oscCrossSum n g J.1).re := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin 4 => false)), hIdRefl]
      congr 1; exact Finset.sum_congr rfl fun g hg => hCrossEq g (Finset.ne_of_mem_erase hg)
    exact hPythBox.trans ((bDot_restrict_fold2_le_sum_reflect N (by omega) B₀).trans_eq hSumEq)

/-- **Exact Infinite-Volume Spin-Wave Energy Limit (Eliminating the `16×` Folding Factor):**
For EVERY fixed finitely supported closed integer 1-current `J : ClosedCurrentZ4`, the free-boundary
box spin-wave energy on centered boxes `Λ_{2n+1}` converges to the exact continuum-momentum 4D
lattice Coulomb energy `coulombEnergy4D J` (factor `1`, with zero folding loss). -/
theorem tendsto_boxSpinWaveEnergy_centeredBox (J : ClosedCurrentZ4) :
    Tendsto (fun n : ℕ => boxSpinWaveEnergy (centeredBoxLo n) (2 * n + 1) J.1)
      atTop (𝓝 (coulombEnergy4D J)) := by
  obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_current J.1
  have hSeqN : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  have hLimTorus : Tendsto (fun n : ℕ => torusCoulombSum (2 * n + 1) J.1) atTop (𝓝 (coulombEnergy4D J)) :=
    (tendsto_torusCoulombSum_coulombEnergy4D J).comp hSeqN
  let crossSum (n : ℕ) : ℝ :=
    ∑ g ∈ (Finset.univ : Finset (Fin 4 → Bool)).erase (fun _ => false), (oscCrossSum n g J.1).re
  have hLimCross : Tendsto crossSum atTop (𝓝 0) := by
    have hEach : ∀ g ∈ (Finset.univ : Finset (Fin 4 → Bool)).erase (fun _ => false),
        Tendsto (fun n => (oscCrossSum n g J.1).re) atTop (𝓝 0) := fun g hg => by
      simpa only [Function.comp_def, Complex.zero_re] using
        (Complex.continuous_re.tendsto 0).comp (tendsto_oscCrossSum_zero J (Finset.ne_of_mem_erase hg))
    simpa [crossSum] using tendsto_finsetSum _ hEach
  have hLimUpper : Tendsto (fun n => torusCoulombSum (2 * n + 1) J.1 + crossSum n) atTop (𝓝 (coulombEnergy4D J)) := by
    simpa using hLimTorus.add hLimCross
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLimTorus hLimUpper ?_ ?_
  · filter_upwards [isExhaustionU1_centeredBox lo₀ L₀, eventually_ge_atTop 1] with n hLe hn1
    exact (boxSpinWaveEnergy_centered_sandwich hn1 (currentInBoxU1_mono hLe hIn₀)).1
  · filter_upwards [isExhaustionU1_centeredBox lo₀ L₀, eventually_ge_atTop 1] with n hLe hn1
    exact (boxSpinWaveEnergy_centered_sandwich hn1 (currentInBoxU1_mono hLe hIn₀)).2

end
end SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
