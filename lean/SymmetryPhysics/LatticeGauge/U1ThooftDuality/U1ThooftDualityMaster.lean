/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftInfiniteVolume

/-!
# Master Theorem: 4D Compact `U(1)` Villain 't Hooft Magnetic Loops & Electric–Magnetic Duality

Bundles the complete formalization of fractional-flux 't Hooft magnetic loops and exact
electric–magnetic duality for 4D compact `U(1)` Villain lattice gauge theory on **free-boundary**
cubical boxes `Λ_L` (dual to **cold / zero-exterior-boundary** closed integer 2-forms):

1. **Exact Symmetries, Homology-Class Surface Independence & All-`β` Free↔Cold Poisson Duality:**
   - Exact `α ↦ α + 1`, `α ↦ 1 - α`, `α ↦ -α` symmetries and reduction to `distToInt α = |α - round α| ∈ [0, 1/2]`.
   - Surface independence within the trivial homology class (`H²(Λ_L; ℤ) = 0`: `f ↦ f + d₁ λ`,
     integer flux shifts `f ↦ f + k`, dependence only on `d₂ f`).
   - Exact all-`β` Poisson duality between the **free-boundary** primal Villain partition function
     at coupling `β` and the **cold-boundary** dual closed integer 2-form ensemble at
     `dualBeta β = 1 / (4π² β)`.
2. **Exact Finite-Box Hodge Factorization, Universal Lower Bound & Supercritical Counterexamples:**
   - `⟨V_{α, f}⟩ = exp(-2π² α² β E_dual(d₂ f)) * 𝔼_mon[cosh(4π² β α ⟨ρ, G₃ d₂ f⟩)]`.
   - Universal all-`β` lower bound `exp(-2π² ‖α‖² β E_dual(S)) ≤ ⟨V_{α, S}⟩ ≤ 1`.
   - Two proved supercritical screening obstructions showing the naive `α²` upper bound fails for
     `α = 2 / 3` (`α > 1 / 2`) and for `S = 2 • S₀` at `α = 1 / 3`.
3. **Small-`β` (`0 < β ≤ 1 / 70`) Monopole-Screening Lower Perimeter Bound:**
   - `exp(-smallBetaPerimeterCoeff β * |coboundary2Z4Supp S|) ≤ u1BulkThooftLiminf β α S ≤ Limsup ≤ 1`,
     with `smallBetaPerimeterCoeff β → 0` and `u1BulkThooftLiminf, Limsup → 1` as `β → 0⁺`.
   - Only this lower perimeter bound and `≤ 1` are proved at small `β` (no nontrivial `< 1` upper bound).
4. **Large-`β` (`β ≥ 170`, strictly nontrivial `< 1` for `β ≥ 186`) Subcritical Dual Coulomb Law:**
   - Under `distToInt α * ‖S‖₂ ≤ 1 / 8000` (small fractional flux and bounded surface), two-sided
     bounds on centered-box `liminf`/`limsup` with exponentially vanishing monopole correction
     `thooftMonopoleCoeff β ‖α‖ ≤ π² ‖α‖² β` for `β ≥ 186`.
5. **Fixed-Loop `β → ∞` Dual Coulomb Limit & Exact Dirac Quantization Product (`2π · distToInt α`):**
   - For fixed `J`, `S`, and small `0 < distToInt α` (`distToInt α * ‖S‖₂ ≤ 1 / 8000`), taking
     `n → ∞` first and `β → ∞` second:
     `√(electricCouplingSq β J * magneticCouplingSqLiminf β α S) → 2π · distToInt α` (and `Limsup`).
6. **Non-Vacuous Concrete Witnesses:** Single-plaquette electric/magnetic loops on `ℤ⁴` (`singlePlaqSurfaceZ4`,
   `rectCurrentZ4 0 1 1 1`) and `Λ_2` counterexample witnesses (`α = 2 / 3` and `2 • S₀` at `α = 1 / 3`).

## Scope Summary

- A perimeter-type bound holds at BOTH small `β` and large `β`; phase separation is reflected in
  the decay-rate scaling (`C(β) → 0` as `β → 0⁺` vs. `2π² ‖α‖² β E_dual` at large `β`), not in
  area vs. perimeter of 't Hooft loops alone (contrast small-`β` Wilson area law).
- Large-`β` infinite-volume statements are for centered-box `liminf`/`limsup` (uniqueness of the
  infinite-volume limit at large `β` is not claimed).
- The general-surface upper bound requires `distToInt α * ‖S‖₂ ≤ 1 / 8000` (small fractional flux
  and bounded surface; extending to arbitrary loop sizes at fixed `α` or to `0 < ‖α‖ ≤ 1 / 2`
  remains open). The `β → ∞` limit is taken for a fixed loop after infinite volume. Nothing is
  claimed for intermediate `β` (`1 / 70 < β < 170`) or for an exact Coulomb law / massless photon
  at finite `β`.
-/

open scoped Real BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.U1ThooftDuality

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1NoMassGap
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

noncomputable section

/-! ### 1. Strict Positivity of `coulombEnergy4D` & Concrete `ℤ⁴` Single-Plaquette Witness -/

section ConcreteWitnesses

/-- Elementary `L²` bound `‖d₁* B‖₂² ≤ 24 ‖B‖₂²` on any finite 4D box `Λ_L`. -/
private lemma bDot_bdAdj1_le_24 (L : Fin 4 → ℕ) (B : BCochain ℝ L 2) :
    bDot ℝ (bdAdj ℝ L 1 B) (bdAdj ℝ L 1 B) ≤ 24 * bDot ℝ B B := by
  have hPt : ∀ e : BoxCell L 1, (bdAdj ℝ L 1 B e) ^ 2 ≤ 6 * ∑ p ∈ edgeIncPlaqs e, (B p) ^ 2 := fun e => by
    have hAbs : |bdAdj ℝ L 1 B e| ≤ ∑ p ∈ edgeIncPlaqs e, |B p| := by
      simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hSub : ∀ ν : Fin 4,
          |if h : ν ∉ e.1.1.1 then (orientSign ν (insert ν e.1.1.1) : ℝ) *
            ((if hpos : 0 < (e.1.2 ν).val then B (boxCofaceBack e ν h hpos) else 0) -
             (if hlt : (e.1.2 ν).val + 1 < L ν then B (boxCofaceFwd e ν h hlt) else 0)) else 0| ≤
          ∑ p ∈ (if h : ν ∉ e.1.1.1 then
            (if hpos : 0 < (e.1.2 ν).val then {boxCofaceBack e ν h hpos} else ∅) ∪
            (if hlt : (e.1.2 ν).val + 1 < L ν then {boxCofaceFwd e ν h hlt} else ∅) else ∅), |B p| := fun ν => by
        by_cases hν : ν ∉ e.1.1.1
        · rw [dif_pos hν, dif_pos hν, abs_mul]
          have hSign : |(orientSign ν (insert ν e.1.1.1) : ℝ)| = 1 := by
            have h1 : (orientSign ν (insert ν e.1.1.1) : ℝ) ^ 2 = 1 := by
              have hZ := orientSign_sq ν (insert ν e.1.1.1)
              exact_mod_cast (show (orientSign ν (insert ν e.1.1.1)) ^ 2 = 1 by rw [sq]; exact hZ)
            exact sq_eq_one_iff.mp (by rw [sq_abs]; exact h1) |>.elim (fun h => h) (fun h => by linarith [abs_nonneg (orientSign ν (insert ν e.1.1.1) : ℝ)])
          rw [hSign, one_mul]
          by_cases hpos : 0 < (e.1.2 ν).val <;> by_cases hlt : (e.1.2 ν).val + 1 < L ν
          · rw [dif_pos hpos, dif_pos hlt, dif_pos hpos, dif_pos hlt]
            have hNe : boxCofaceBack e ν hν hpos ≠ boxCofaceFwd e ν hν hlt := fun h => by
              have hv := congrArg (fun q : BoxCell L 2 => (q.1.2 ν).val) h
              simp [boxCofaceBack, boxCofaceFwd, boxStepBack_self] at hv; omega
            rw [Finset.sum_union (Finset.disjoint_singleton.mpr hNe), Finset.sum_singleton, Finset.sum_singleton]
            exact abs_sub _ _
          · rw [dif_pos hpos, dif_neg hlt, dif_pos hpos, dif_neg hlt, sub_zero, Finset.union_empty, Finset.sum_singleton]
          · rw [dif_neg hpos, dif_pos hlt, dif_neg hpos, dif_pos hlt, zero_sub, abs_neg, Finset.empty_union, Finset.sum_singleton]
          · rw [dif_neg hpos, dif_neg hlt, dif_neg hpos, dif_neg hlt]; simp
        · rw [dif_neg hν, dif_neg hν]; simp
      refine (Finset.sum_le_sum fun ν _ => hSub ν).trans ?_
      have hDisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 4)) (fun ν : Fin 4 =>
          if h : ν ∉ e.1.1.1 then
            (if hpos : 0 < (e.1.2 ν).val then {boxCofaceBack e ν h hpos} else (∅ : Finset (BoxCell L 2))) ∪
            (if hlt : (e.1.2 ν).val + 1 < L ν then {boxCofaceFwd e ν h hlt} else (∅ : Finset (BoxCell L 2)))
          else (∅ : Finset (BoxCell L 2))) := by
        intro ν₁ _ ν₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p hp₁ hp₂
        dsimp only at hp₁ hp₂
        by_cases h1 : ν₁ ∉ e.1.1.1
        · by_cases h2 : ν₂ ∉ e.1.1.1
          · rw [dif_pos h1] at hp₁; rw [dif_pos h2] at hp₂
            have hDir1 : p.1.1.1 = insert ν₁ e.1.1.1 := by
              rcases Finset.mem_union.mp hp₁ with ha | hb
              · split_ifs at ha <;> simp at ha; subst ha; rfl
              · split_ifs at hb <;> simp at hb; subst hb; rfl
            have hDir2 : p.1.1.1 = insert ν₂ e.1.1.1 := by
              rcases Finset.mem_union.mp hp₂ with ha | hb
              · split_ifs at ha <;> simp at ha; subst ha; rfl
              · split_ifs at hb <;> simp at hb; subst hb; rfl
            have hMem : ν₁ ∈ insert ν₂ e.1.1.1 := by rw [← hDir2, hDir1]; exact Finset.mem_insert_self _ _
            exact (Finset.mem_insert.mp hMem).elim hne h1
          · rw [dif_neg h2] at hp₂; exact absurd hp₂ (Finset.notMem_empty _)
        · rw [dif_neg h1] at hp₁; exact absurd hp₁ (Finset.notMem_empty _)
      rw [← Finset.sum_biUnion hDisj]; rfl
    have hCS : (∑ p ∈ edgeIncPlaqs e, |B p|) ^ 2 ≤ ((edgeIncPlaqs e).card : ℝ) * ∑ p ∈ edgeIncPlaqs e, (B p) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (edgeIncPlaqs e) (fun _ => (1 : ℝ)) (fun p => |B p|)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h; exact h
    calc (bdAdj ℝ L 1 B e) ^ 2 = |bdAdj ℝ L 1 B e| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ p ∈ edgeIncPlaqs e, |B p|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
      _ ≤ ((edgeIncPlaqs e).card : ℝ) * ∑ p ∈ edgeIncPlaqs e, (B p) ^ 2 := hCS
      _ ≤ 6 * ∑ p ∈ edgeIncPlaqs e, (B p) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_edgeIncPlaqs_le e) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hSwap : (∑ e : BoxCell L 1, ∑ p ∈ edgeIncPlaqs e, (B p) ^ 2) =
      ∑ p : BoxCell L 2, ((boxPlaqEdges p).card : ℝ) * (B p) ^ 2 := by
    have h1 : ∀ e : BoxCell L 1, (∑ p ∈ edgeIncPlaqs e, (B p) ^ 2) =
        ∑ p : BoxCell L 2, if e ∈ boxPlaqEdges p then (B p) ^ 2 else 0 := fun e => by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext p; simp [mem_boxPlaqEdges_iff_mem_edgeIncPlaqs]) fun _ _ => rfl
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hFilt : Finset.filter (fun e : BoxCell L 1 => e ∈ boxPlaqEdges p) Finset.univ = boxPlaqEdges p := by
        ext e; simp
      rw [hFilt]
  have hCardPlaq : ∀ p : BoxCell L 2, (boxPlaqEdges p).card ≤ 4 := fun p => by
    unfold boxPlaqEdges
    calc (Finset.univ.biUnion fun μ : Fin 4 => if h : μ ∈ p.1.1.1 then {boxFacePlus p μ h, boxFaceMinus p μ h} else ∅).card
        ≤ ∑ μ : Fin 4, (if h : μ ∈ p.1.1.1 then ({boxFacePlus p μ h, boxFaceMinus p μ h} : Finset (BoxCell L 1)) else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ μ : Fin 4, if μ ∈ p.1.1.1 then 2 else 0 := Finset.sum_le_sum fun μ _ => by
          by_cases hμ : μ ∈ p.1.1.1
          · rw [dif_pos hμ, if_pos hμ]; exact Finset.card_le_two
          · rw [dif_neg hμ, if_neg hμ]; simp
      _ = 2 * p.1.1.1.card := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
          have hFilt : Finset.filter (fun μ : Fin 4 => μ ∈ p.1.1.1) Finset.univ = p.1.1.1 := by ext μ; simp
          rw [hFilt]
      _ = 4 := by rw [p.1.1.2]
  calc bDot ℝ (bdAdj ℝ L 1 B) (bdAdj ℝ L 1 B)
      = ∑ e : BoxCell L 1, (bdAdj ℝ L 1 B e) ^ 2 := Finset.sum_congr rfl fun _ _ => (sq _).symm
    _ ≤ ∑ e : BoxCell L 1, 6 * ∑ p ∈ edgeIncPlaqs e, (B p) ^ 2 := Finset.sum_le_sum fun e _ => hPt e
    _ = 6 * ∑ p : BoxCell L 2, ((boxPlaqEdges p).card : ℝ) * (B p) ^ 2 := by rw [← Finset.mul_sum, hSwap]
    _ ≤ 6 * ∑ p : BoxCell L 2, 4 * (B p) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hCardPlaq p) (sq_nonneg _)) (by norm_num)
    _ = 24 * bDot ℝ B B := by unfold bDot; rw [← Finset.mul_sum]; simp_rw [sq]; ring

/-- Every nonzero closed integer 1-current `J : ClosedCurrentZ4` has strictly positive 4D lattice
Coulomb energy: `(1 / 24) * ∑_{e ∈ supp(J)} (J e)² ≤ coulombEnergy4D J`, hence `0 < coulombEnergy4D J`. -/
theorem coulombEnergy4D_pos_of_ne_zero {J : ClosedCurrentZ4} (hne : J ≠ 0) :
    0 < coulombEnergy4D J := by
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : LinkZ4, J.1 e₀ ≠ 0 := by
    by_contra hAll; push Not at hAll; exact hne (Subtype.ext (Finsupp.ext hAll))
  obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_current J.1
  have hGe : (1 / 24 : ℝ) * (J.1 e₀ : ℝ) ^ 2 ≤ coulombEnergy4D J := by
    refine ge_of_tendsto (tendsto_boxSpinWaveEnergy_centeredBox J) ?_
    filter_upwards [isExhaustionU1_centeredBox lo₀ L₀, eventually_ge_atTop 1] with n hLe _
    have hIn : CurrentInBoxU1 (centeredBoxLo n) (isoL (2 * n + 1)) J.1 := currentInBoxU1_mono hLe hIn₀
    obtain ⟨S, hS⟩ := exists_box_surface_of_currentInBox hIn
    have : NeZero (2 * n + 1) := ⟨by omega⟩
    rw [boxSpinWaveEnergy_eq_bDot_spinWaveField2 (centeredBoxLo n) (2 * n + 1) J.1 hS]
    have h24 := bDot_bdAdj1_le_24 (isoL (2 * n + 1)) (spinWaveField2 (isoL (2 * n + 1)) (intToReal2 S))
    have hAdjEq : bdAdj ℝ (isoL (2 * n + 1)) 1 (spinWaveField2 (isoL (2 * n + 1)) (intToReal2 S)) =
        fun e => (restrictCurrentToBox (centeredBoxLo n) (isoL (2 * n + 1)) J.1 e : ℝ) := by
      rw [bdAdj_spinWaveField2]
      ext e; rw [← hS]; simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk, intToReal2, Int.cast_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_; split_ifs <;> push_cast <;> ring
    rw [hAdjEq] at h24
    have heIn := hIn e₀ (Finsupp.mem_support_iff.mpr he₀)
    let c₀ : BoxCell (isoL (2 * n + 1)) 1 :=
      ⟨(dir1Equiv e₀.1, fun σ => ⟨(e₀.2 σ - centeredBoxLo n σ).toNat, by have := heIn σ; split_ifs at this <;> omega⟩),
       fun σ hσ => by
         dsimp only; have hEq : σ = e₀.1 := by simpa [dir1Equiv, dir1] using hσ
         have := heIn σ; rw [if_pos hEq] at this; omega⟩
    have hEmb : embedBoxCell1 (centeredBoxLo n) c₀ = e₀ :=
      Prod.ext (by simp [embedBoxCell1, c₀]) (funext fun σ => by
        have := heIn σ; change centeredBoxLo n σ + ((e₀.2 σ - centeredBoxLo n σ).toNat : ℤ) = e₀.2 σ; omega)
    have hSingle : (J.1 e₀ : ℝ) ^ 2 ≤ bDot ℝ (fun e => (restrictCurrentToBox (centeredBoxLo n) (isoL (2 * n + 1)) J.1 e : ℝ))
        (fun e => (restrictCurrentToBox (centeredBoxLo n) (isoL (2 * n + 1)) J.1 e : ℝ)) := by
      have hTerm : (J.1 e₀ : ℝ) ^ 2 = (restrictCurrentToBox (centeredBoxLo n) (isoL (2 * n + 1)) J.1 c₀ : ℝ) *
          (restrictCurrentToBox (centeredBoxLo n) (isoL (2 * n + 1)) J.1 c₀ : ℝ) := by
        unfold restrictCurrentToBox; rw [hEmb, sq]
      rw [hTerm]; exact Finset.single_le_sum (f := fun e => (restrictCurrentToBox (centeredBoxLo n) (isoL (2 * n + 1)) J.1 e : ℝ) *
        (restrictCurrentToBox (centeredBoxLo n) (isoL (2 * n + 1)) J.1 e : ℝ)) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ c₀)
    unfold intToReal2 at h24
    linarith
  have hPos : (0 : ℝ) < (J.1 e₀ : ℝ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast he₀)
  linarith

/-- Single unit `(0, 1)`-plaquette at the origin of `ℤ⁴`. -/
def originPlaqZ4 : PlaqZ4 := (⟨(0, 1), by decide⟩, 0)

/-- Single-plaquette integer 2-current `1_{originPlaqZ4} : Current2Z4` on `ℤ⁴`. -/
def singlePlaqSurfaceZ4 : Current2Z4 := Finsupp.single originPlaqZ4 1

lemma singlePlaqSurfaceZ4_support : singlePlaqSurfaceZ4.support = {originPlaqZ4} := by
  ext p
  simp only [singlePlaqSurfaceZ4, Finsupp.mem_support_iff, Finsupp.single_apply, Finset.mem_singleton]
  by_cases h : originPlaqZ4 = p
  · subst h; simp
  · rw [if_neg h]; exact ⟨fun h0 => absurd rfl h0, fun h' => absurd h'.symm h⟩

lemma surfaceNormSqZ4_singlePlaq : surfaceNormSqZ4 singlePlaqSurfaceZ4 = 1 := by
  unfold surfaceNormSqZ4
  rw [singlePlaqSurfaceZ4_support, Finset.sum_singleton]
  simp [singlePlaqSurfaceZ4]

lemma singlePlaqSurfaceZ4_coboundary_ne_zero :
    coboundary2Z4 singlePlaqSurfaceZ4 (⟨{0, 1, 2}, by decide⟩, 0) ≠ 0 := by
  let c₀ : Dir 3 := ⟨{0, 1, 2}, by decide⟩
  change coboundary2Z4 singlePlaqSurfaceZ4 (c₀, 0) ≠ 0
  unfold coboundary2Z4 singlePlaqSurfaceZ4
  have hSum : (∑ μ : Fin 4, if hμ : μ ∈ c₀.1 then
      (orientSign μ c₀.1 : ℤ) *
        (Finsupp.single originPlaqZ4 (1 : ℤ) (dir2ToPlaqZ4 ⟨c₀.1.erase μ, card_erase_of_mem c₀.2 hμ⟩ (stepZ4 0 μ)) -
         Finsupp.single originPlaqZ4 (1 : ℤ) (dir2ToPlaqZ4 ⟨c₀.1.erase μ, card_erase_of_mem c₀.2 hμ⟩ 0))
      else 0) = -1 := by
    rw [Fin.sum_univ_four]
    have h0 : (0 : Fin 4) ∈ c₀.1 := by decide
    have h1 : (1 : Fin 4) ∈ c₀.1 := by decide
    have h2 : (2 : Fin 4) ∈ c₀.1 := by decide
    have h3 : (3 : Fin 4) ∉ c₀.1 := by decide
    rw [dif_pos h0, dif_pos h1, dif_pos h2, dif_neg h3]
    have hD0 : dir2ToPlaqZ4 ⟨c₀.1.erase 0, card_erase_of_mem c₀.2 h0⟩ (stepZ4 0 0) ≠ originPlaqZ4 := fun h => by
      have := congrArg (fun p : PlaqZ4 => p.2 0) h; simp [dir2ToPlaqZ4, stepZ4, originPlaqZ4] at this
    have hD0' : dir2ToPlaqZ4 ⟨c₀.1.erase 0, card_erase_of_mem c₀.2 h0⟩ 0 ≠ originPlaqZ4 := fun h => by
      have hEq : (c₀.1.erase 0).min' (Finset.card_pos.mp (by rw [card_erase_of_mem c₀.2 h0]; omega)) = 0 :=
        congrArg (fun p : PlaqZ4 => p.1.1.1) h
      have hMem := Finset.min'_mem (c₀.1.erase 0) (Finset.card_pos.mp (by rw [card_erase_of_mem c₀.2 h0]; omega))
      rw [hEq] at hMem
      exact Finset.notMem_erase 0 c₀.1 hMem
    have hD1 : dir2ToPlaqZ4 ⟨c₀.1.erase 1, card_erase_of_mem c₀.2 h1⟩ (stepZ4 0 1) ≠ originPlaqZ4 := fun h => by
      have := congrArg (fun p : PlaqZ4 => p.2 1) h; simp [dir2ToPlaqZ4, stepZ4, originPlaqZ4] at this
    have hD1' : dir2ToPlaqZ4 ⟨c₀.1.erase 1, card_erase_of_mem c₀.2 h1⟩ 0 ≠ originPlaqZ4 := fun h => by
      have hEq : (c₀.1.erase 1).max' (Finset.card_pos.mp (by rw [card_erase_of_mem c₀.2 h1]; omega)) = 1 :=
        congrArg (fun p : PlaqZ4 => p.1.1.2) h
      have hMem := Finset.max'_mem (c₀.1.erase 1) (Finset.card_pos.mp (by rw [card_erase_of_mem c₀.2 h1]; omega))
      rw [hEq] at hMem
      exact Finset.notMem_erase 1 c₀.1 hMem
    have hD2 : dir2ToPlaqZ4 ⟨c₀.1.erase 2, card_erase_of_mem c₀.2 h2⟩ (stepZ4 0 2) ≠ originPlaqZ4 := fun h => by
      have := congrArg (fun p : PlaqZ4 => p.2 2) h; simp [dir2ToPlaqZ4, stepZ4, originPlaqZ4] at this
    have hD2' : dir2ToPlaqZ4 ⟨c₀.1.erase 2, card_erase_of_mem c₀.2 h2⟩ 0 = originPlaqZ4 := by
      have hSet : c₀.1.erase 2 = {0, 1} := by decide
      refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) rfl
      · dsimp [dir2ToPlaqZ4, originPlaqZ4]
        refine le_antisymm (Finset.min'_le _ 0 (by rw [hSet]; decide)) (Finset.le_min' _ _ _ fun x hx => ?_)
        rw [hSet] at hx; fin_cases x <;> simp at hx ⊢
      · dsimp [dir2ToPlaqZ4, originPlaqZ4]
        refine le_antisymm (Finset.max'_le _ _ _ fun x hx => ?_) (Finset.le_max' _ 1 (by rw [hSet]; decide))
        rw [hSet] at hx; fin_cases x <;> simp at hx ⊢
    have hS2 : orientSign 2 c₀.1 = 1 := by decide
    rw [Finsupp.single_eq_of_ne hD0, Finsupp.single_eq_of_ne hD0',
      Finsupp.single_eq_of_ne hD1, Finsupp.single_eq_of_ne hD1',
      Finsupp.single_eq_of_ne hD2, hD2', Finsupp.single_eq_same, hS2]
    ring
  rw [hSum]; norm_num

lemma dualCoulombEnergy4D_singlePlaq_pos : 0 < dualCoulombEnergy4D singlePlaqSurfaceZ4 :=
  dualCoulombEnergy4D_pos_of_nonempty singlePlaqSurfaceZ4
    ⟨(⟨{0, 1, 2}, by decide⟩, 0), (mem_coboundary2Z4Supp_iff _ _).mpr singlePlaqSurfaceZ4_coboundary_ne_zero⟩

lemma singlePlaqSurfaceZ4_coboundary_card_le : (coboundary2Z4Supp singlePlaqSurfaceZ4).card ≤ 4 := by
  unfold coboundary2Z4Supp
  refine (Finset.card_filter_le _ _).trans ?_
  rw [singlePlaqSurfaceZ4_support, Finset.singleton_biUnion]
  unfold plaqCofaceCubesZ4
  refine Finset.card_biUnion_le.trans ?_
  have hEach : ∀ μ : Fin 4,
      (if hμ : μ ∉ ({originPlaqZ4.1.1.1, originPlaqZ4.1.1.2} : Finset (Fin 4)) then
        ({(⟨insert μ {originPlaqZ4.1.1.1, originPlaqZ4.1.1.2}, by
              rw [Finset.card_insert_of_notMem hμ, Finset.card_pair originPlaqZ4.1.2.ne]⟩, originPlaqZ4.2),
          (⟨insert μ {originPlaqZ4.1.1.1, originPlaqZ4.1.1.2}, by
              rw [Finset.card_insert_of_notMem hμ, Finset.card_pair originPlaqZ4.1.2.ne]⟩,
            Function.update originPlaqZ4.2 μ (originPlaqZ4.2 μ - 1))} : Finset (Dir 3 × SiteZ4))
       else ∅).card ≤ if μ ∉ ({(0 : Fin 4), 1} : Finset (Fin 4)) then 2 else 0 := fun μ => by
    by_cases hμ : μ ∉ ({(0 : Fin 4), 1} : Finset (Fin 4))
    · have hμ' : μ ∉ ({originPlaqZ4.1.1.1, originPlaqZ4.1.1.2} : Finset (Fin 4)) := hμ
      rw [dif_pos hμ', if_pos hμ]; exact Finset.card_le_two
    · have hμ' : ¬ μ ∉ ({originPlaqZ4.1.1.1, originPlaqZ4.1.1.2} : Finset (Fin 4)) := hμ
      rw [dif_neg hμ', if_neg hμ]; simp
  exact (Finset.sum_le_sum fun μ _ => hEach μ).trans (by decide)

lemma rectCurrentZ4_single_plaq_ne_zero : rectCurrentZ4 0 1 1 1 ≠ 0 := by
  intro h0
  have h1 : (rectCurrentZ4 0 1 1 1).1 ((0 : Fin 4), (0 : SiteZ4)) = 0 := by rw [h0]; rfl
  have h2 : (rectCurrentZ4 0 1 1 1).1 ((0 : Fin 4), (0 : SiteZ4)) = 1 := by
    have hEq : rectCurrentZ4 0 1 1 1 = plaqCurrentZ4 (⟨(0, 3), by decide⟩, 0) := by
      unfold rectCurrentZ4
      rw [one_zsmul, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one]
      congr 1; refine Prod.ext rfl (funext fun ρ => ?_)
      simp only [Fin.val_zero, Nat.cast_zero, Pi.zero_apply, add_zero, ite_self]
    rw [hEq]
    change plaqCurrentRaw (⟨(0, 3), by decide⟩, 0) ((0 : Fin 4), (0 : SiteZ4)) = 1
    unfold plaqCurrentRaw
    have hne1 : ((0 : Fin 4), (0 : SiteZ4)) ≠ ((3 : Fin 4), stepZ4 (0 : SiteZ4) 0) := fun h => by
      have := congrArg Prod.fst h; exact absurd this (by decide)
    have hne2 : ((0 : Fin 4), (0 : SiteZ4)) ≠ ((0 : Fin 4), stepZ4 (0 : SiteZ4) 3) := fun h => by
      have := congrFun (congrArg Prod.snd h) 3; simp [stepZ4] at this
    have hne3 : ((0 : Fin 4), (0 : SiteZ4)) ≠ ((3 : Fin 4), (0 : SiteZ4)) := fun h => by
      have := congrArg Prod.fst h; exact absurd this (by decide)
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2, Finsupp.single_eq_of_ne hne3]
    norm_num
  omega

lemma coulombEnergy4D_single_plaq_pos : 0 < coulombEnergy4D (rectCurrentZ4 0 1 1 1) :=
  coulombEnergy4D_pos_of_ne_zero rectCurrentZ4_single_plaq_ne_zero

/-! ### 2. Headline Master Theorems & Non-Vacuous Witnesses -/

/-- **Witness 1 — Supercritical Screening Counterexamples (`α = 2 / 3` and `2 • S₀` at `α = 1 / 3`):**
Proves on `Λ_2` that the naive `α²` upper bound fails both for `α = 2 / 3 > 1 / 2` (by exact
`1 - α` reflection symmetry, normalized log-decay rate `≤ 1 / 4`) and for the double-multiplicity
surface `2 • S₀` at `α = 1 / 3 ≤ 1 / 2` (normalized log-decay rate `≤ 1 / 4`). -/
theorem u1_thooft_master_supercritical_counterexamples :
    (∃ S : BCochain ℤ (isoL 2) 2, ∃ c > 0, ∀ β > 0,
      Real.exp (-(2 * Real.pi ^ 2 * (2 / 3 : ℝ) ^ 2 * β - c * β) * boxDualCoulombEnergy (isoL 2) (intToReal2 S)) ≤
        u1ThooftExpect (isoL 2) β (2 / 3) (intToReal2 S) ∧
      -Real.log (u1ThooftExpect (isoL 2) β (2 / 3) (intToReal2 S)) /
        (2 * Real.pi ^ 2 * (2 / 3 : ℝ) ^ 2 * β * boxDualCoulombEnergy (isoL 2) (intToReal2 S)) ≤ 1 / 4) ∧
    (∃ S : BCochain ℤ (isoL 2) 2, ∃ c > 0, ∀ β > 0,
      Real.exp (-(2 * Real.pi ^ 2 * (1 / 3 : ℝ) ^ 2 * β - c * β) * boxDualCoulombEnergy (isoL 2) (intToReal2 S)) ≤
        u1ThooftExpect (isoL 2) β (1 / 3) (intToReal2 S) ∧
      -Real.log (u1ThooftExpect (isoL 2) β (1 / 3) (intToReal2 S)) /
        (2 * Real.pi ^ 2 * (1 / 3 : ℝ) ^ 2 * β * boxDualCoulombEnergy (isoL 2) (intToReal2 S)) ≤ 1 / 4) := by
  let S₀ : BCochain ℤ (isoL 2) 2 := boxRectSurface 2 1 1
  have hNe : bd ℝ (isoL 2) 2 (intToReal2 S₀) ≠ 0 := boxRectSurface_single_plaq_bd2_ne_zero
  have hEPos : 0 < boxDualCoulombEnergy (isoL 2) (intToReal2 S₀) :=
    boxDualCoulombEnergy_pos_of_bd2_ne_zero (isoL 2) hNe
  refine ⟨⟨S₀, 2 * Real.pi ^ 2 / 3, by positivity, fun β hβ => ?_⟩,
    ⟨(2 : ℤ) • S₀, Real.pi ^ 2 / 6, by positivity, fun β hβ => ?_⟩⟩
  · have hObs := (u1ThooftExpect_supercritical_wrapping_obstruction (isoL 2) hβ (α := 2 / 3)
      (by norm_num) (by norm_num) hNe).1
    have hQuarter : ((1 - (2 / 3 : ℝ)) / (2 / 3 : ℝ)) ^ 2 = 1 / 4 := by norm_num
    rw [hQuarter] at hObs
    have hLo : Real.exp (-2 * Real.pi ^ 2 * (1 / 3 : ℝ) ^ 2 * β * boxDualCoulombEnergy (isoL 2) (intToReal2 S₀)) ≤
        u1ThooftExpect (isoL 2) β (2 / 3) (intToReal2 S₀) := by
      have hSym : u1ThooftExpect (isoL 2) β (2 / 3) (intToReal2 S₀) =
          u1ThooftExpect (isoL 2) β (1 / 3) (intToReal2 S₀) := by
        have hEq : (1 / 3 : ℝ) = 1 - (2 / 3 : ℝ) := by norm_num
        rw [hEq, u1ThooftExpect_one_sub_alpha (isoL 2) hβ (2 / 3) S₀]
      rw [hSym]; exact u1ThooftExpect_ge_exp_neg_dualCoulomb (isoL 2) hβ (1 / 3) (intToReal2 S₀)
    have hExpEq : -(2 * Real.pi ^ 2 * (2 / 3 : ℝ) ^ 2 * β - 2 * Real.pi ^ 2 / 3 * β) *
        boxDualCoulombEnergy (isoL 2) (intToReal2 S₀) =
        -2 * Real.pi ^ 2 * (1 / 3 : ℝ) ^ 2 * β * boxDualCoulombEnergy (isoL 2) (intToReal2 S₀) := by ring
    rw [hExpEq]
    exact ⟨hLo, hObs⟩
  · obtain ⟨hEqExpect, hEqE, hObs⟩ := u1ThooftExpect_double_surface_obstruction (isoL 2) hβ hNe
    have hLo : Real.exp (-2 * Real.pi ^ 2 * (1 / 3 : ℝ) ^ 2 * β * boxDualCoulombEnergy (isoL 2) (intToReal2 S₀)) ≤
        u1ThooftExpect (isoL 2) β (1 / 3) (intToReal2 ((2 : ℤ) • S₀)) := by
      rw [hEqExpect]; exact u1ThooftExpect_ge_exp_neg_dualCoulomb (isoL 2) hβ (1 / 3) (intToReal2 S₀)
    have hExpEq : -(2 * Real.pi ^ 2 * (1 / 3 : ℝ) ^ 2 * β - Real.pi ^ 2 / 6 * β) *
        boxDualCoulombEnergy (isoL 2) (intToReal2 ((2 : ℤ) • S₀)) =
        -2 * Real.pi ^ 2 * (1 / 3 : ℝ) ^ 2 * β * boxDualCoulombEnergy (isoL 2) (intToReal2 S₀) := by
      rw [hEqE]; ring
    rw [hExpEq]
    exact ⟨hLo, hObs⟩

/-- **Witness 2 — Small-`β` Monopole Screening (`0 < β ≤ 1 / 70`, `β → 0⁺`) for `singlePlaqSurfaceZ4`:**
At every `α : ℝ` (including `α = 1 / 2`), `exp(-4 * smallBetaPerimeterCoeff β) ≤ u1BulkThooftLiminf ≤ Limsup ≤ 1`,
and both converge to `1` as `β → 0⁺`. -/
theorem u1_thooft_master_smallBeta_screening_witness (α : ℝ) :
    (∀ {β : ℝ}, 0 < β → β ≤ 1 / 70 →
      Real.exp (-(4 * smallBetaPerimeterCoeff β)) ≤ u1BulkThooftLiminf β α singlePlaqSurfaceZ4 ∧
      u1BulkThooftLiminf β α singlePlaqSurfaceZ4 ≤ u1BulkThooftLimsup β α singlePlaqSurfaceZ4 ∧
      u1BulkThooftLimsup β α singlePlaqSurfaceZ4 ≤ 1) ∧
    Tendsto (fun β : ℝ => u1BulkThooftLiminf β α singlePlaqSurfaceZ4) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun β : ℝ => u1BulkThooftLimsup β α singlePlaqSurfaceZ4) (𝓝[>] 0) (𝓝 1) := by
  refine ⟨fun {β} hβ0 hβ => ?_, tendsto_u1BulkThooft_smallBeta_one α singlePlaqSurfaceZ4⟩
  obtain ⟨h1, h2, h3⟩ := u1BulkThooft_smallBeta_perimeter_bound hβ0 hβ α singlePlaqSurfaceZ4
  have hCard : ((coboundary2Z4Supp singlePlaqSurfaceZ4).card : ℝ) ≤ 4 := by
    exact_mod_cast singlePlaqSurfaceZ4_coboundary_card_le
  have hExp : Real.exp (-(4 * smallBetaPerimeterCoeff β)) ≤
      Real.exp (-(smallBetaPerimeterCoeff β * ((coboundary2Z4Supp singlePlaqSurfaceZ4).card : ℝ))) :=
    Real.exp_le_exp.mpr (by nlinarith [smallBetaPerimeterCoeff_pos β])
  exact ⟨hExp.trans h1, h2, h3⟩

/-- **Witness 3 — Large-`β` Dual Coulomb Law (`β ≥ 170`, nontrivial `< 1` for `β ≥ 186`) &
Exact Fixed-Loop `β → ∞` Dirac Quantization Product (`2π · distToInt α`) for Single Plaquettes:**
Instantiates `u1BulkThooft_largeBeta_two_sided`, `u1BulkThooft_largeBeta_nontrivial_upper`,
`u1BulkThooft_asymptotic_dual_coulomb`, and `u1_dirac_quantization_product` on
`J₀ = rectCurrentZ4 0 1 1 1`, `S₀ = singlePlaqSurfaceZ4`, and `α = 1 - 1 / 8000`
(so `distToInt α = 1 / 8000`, explicitly witnessing that the Dirac product is `2π · distToInt α`
rather than `2π · α`!). -/
theorem u1_thooft_master_largeBeta_and_dirac_witness :
    let J₀ := rectCurrentZ4 0 1 1 1
    let S₀ := singlePlaqSurfaceZ4
    let α : ℝ := 1 - 1 / 8000
    0 < coulombEnergy4D J₀ ∧ 0 < dualCoulombEnergy4D S₀ ∧
    distToInt α = 1 / 8000 ∧
    (∀ {β : ℝ}, 186 ≤ β →
      Real.exp (-2 * Real.pi ^ 2 * (1 / 8000 : ℝ) ^ 2 * β * dualCoulombEnergy4D S₀) ≤
        u1BulkThooftLiminf β α S₀ ∧
      u1BulkThooftLimsup β α S₀ ≤
        Real.exp (-Real.pi ^ 2 * (1 / 8000 : ℝ) ^ 2 * β * dualCoulombEnergy4D S₀)) ∧
    Tendsto (fun β : ℝ => Real.sqrt (electricCouplingSq β J₀ * magneticCouplingSqLiminf β α S₀))
      atTop (𝓝 (2 * Real.pi * (1 / 8000 : ℝ))) ∧
    Tendsto (fun β : ℝ => Real.sqrt (electricCouplingSq β J₀ * magneticCouplingSqLimsup β α S₀))
      atTop (𝓝 (2 * Real.pi * (1 / 8000 : ℝ))) := by
  dsimp only
  have hDist : distToInt (1 - 1 / 8000 : ℝ) = 1 / 8000 := by
    have h1 : distToInt (1 / 8000 : ℝ) = 1 / 8000 := distToInt_eq_self_of_nonneg_of_le_half (by norm_num) (by norm_num)
    unfold distToInt at h1 ⊢
    have hR : round (1 - 1 / 8000 : ℝ) = 1 := by
      rw [round_eq]; norm_num
    rw [hR]; norm_num
  have hNorm : distToInt (1 - 1 / 8000 : ℝ) * Real.sqrt (surfaceNormSqZ4 singlePlaqSurfaceZ4) ≤ 1 / 8000 := by
    rw [hDist, surfaceNormSqZ4_singlePlaq, Real.sqrt_one, mul_one]
  have hDirac := u1_dirac_quantization_product (rectCurrentZ4 0 1 1 1) coulombEnergy4D_single_plaq_pos
    (1 - 1 / 8000) singlePlaqSurfaceZ4 dualCoulombEnergy4D_singlePlaq_pos (by rw [hDist]; norm_num) hNorm
  rw [hDist] at hDirac
  refine ⟨coulombEnergy4D_single_plaq_pos, dualCoulombEnergy4D_singlePlaq_pos, hDist, fun hβ => ?_,
    hDirac.2.1, hDirac.2.2.2⟩
  have hLo := (u1BulkThooft_largeBeta_two_sided (by linarith) (1 - 1 / 8000) singlePlaqSurfaceZ4 hNorm).1
  have hHi := u1BulkThooft_largeBeta_nontrivial_upper hβ (1 - 1 / 8000) singlePlaqSurfaceZ4 hNorm
  rw [hDist] at hLo hHi
  exact ⟨hLo, hHi⟩

end ConcreteWitnesses

end
end SymmetryPhysics.LatticeGauge.U1ThooftDuality
