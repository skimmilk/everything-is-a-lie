/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftObservable
import SymmetryPhysics.LatticeGauge.U1NoMassGap.BoxHodgeFactorization

/-!
# Exact Hodge–Monopole Factorization, Universal Dual-Coulomb Lower Bound & Supercritical Obstructions

Establishes the exact finite-box Hodge spin-wave/monopole factorization of the 4D compact `U(1)`
Villain 't Hooft magnetic loop `u1ThooftExpect L β α f` on every **free-boundary** box `Λ_L`
(`H²(Λ_L; ℤ) = H³(Λ_L; ℤ) = 0`):

1. **Finite-Box Dual Coulomb Energy (`boxDualCoulombEnergy L f`):**
   `E_dual(Γ*) := ⟨d₂ f, G₃ d₂ f⟩ = ‖f_⊥‖₂²` (`boxDualCoulombEnergy_eq_bDot_transverse`),
   satisfying surface independence within the same homology class (`boxDualCoulombEnergy_eq_of_bd2_eq`),
   Hodge energy splitting `‖f_∥‖₂² + E_dual(d₂ f) = ‖f‖₂²`, upper bound `E_dual(d₂ f) ≤ ‖f‖₂²`,
   and strict positivity `(1 / 24) ‖d₂ f‖₂² ≤ E_dual(d₂ f)`.
2. **Exact Hodge Factorization (`u1ThooftExpect_eq_hodge_monopole`,
   `u1ThooftExpect_eq_shifted_monopole_ratio`):**
   `⟨V_{α, f}⟩_{Λ_L, β} = exp(-2π² α² β E_dual(d₂ f)) * 𝔼_mon[cosh(4π² β α ⟨ρ, G₃ d₂ f⟩)]`
   `= (∑'_{ρ ∈ ker d₃} exp(-2π² β ⟨ρ + α d₂ f, G₃ (ρ + α d₂ f)⟩)) / Z_mon(β)`.
3. **Universal All-`β` Lower Bounds (`u1ThooftExpect_ge_exp_neg_dualCoulomb`,
   `u1ThooftExpect_ge_exp_neg_distToInt_dualCoulomb`):**
   Since `cosh x ≥ 1`, `exp(-2π² α² β E_dual(d₂ f)) ≤ ⟨V_{α, f}⟩_{Λ_L, β}` for EVERY `β > 0`,
   `α : ℝ`, `f : BCochain ℝ L 2`, and box `Λ_L`; for integer surfaces `S`, reducing to
   `distToInt α = |α - round α| ∈ [0, 1/2]` sharpens this to
   `exp(-2π² (distToInt α)² β E_dual(d₂ S)) ≤ ⟨V_{α, S}⟩_{Λ_L, β}` (opposite in sign to the
   Wilson upper bound `⟨W_J⟩ ≤ exp(-E(J) / (2β))`, reflecting magnetic screening by monopoles).
4. **Proved Supercritical Obstructions:**
   - Wrapping obstruction for `α ∈ (1/2, 1)` (`u1ThooftExpect_supercritical_wrapping_obstruction`):
     `-log ⟨V_{α, S}⟩ / (2π² α² β E_dual(d₂ S)) ≤ ((1 - α) / α)² < 1` at every `β > 0`
     (in particular `≤ 1 / 4` at `α = 2 / 3`).
   - Double-charge screening obstruction even at `α = 1 / 3 ∈ (0, 1 / 2)`
     (`u1ThooftExpect_double_surface_obstruction`): for `S = 2 • S₀`,
     `-log ⟨V_{1/3, 2 S₀}⟩ / (2π² (1/3)² β E_dual(d₂ (2 S₀))) ≤ 1 / 4` at every `β > 0`,
     with explicit non-vacuous witness `S₀ = boxRectSurface 2 1 1` on `Λ_2`.
-/

open scoped Real ENNReal BigOperators Topology

namespace SymmetryPhysics.LatticeGauge.U1ThooftDuality

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1NoMassGap

noncomputable section

/-! ### 1. Finite-Box Dual Coulomb Energy `E_dual(d₂ f) = ⟨d₂ f, G₃ d₂ f⟩ = ‖f_⊥‖₂²` -/

section DualCoulombEnergy

/-- Finite-box dual Coulomb energy `E_dual(d₂ f) := ⟨d₂ f, G₃ (d₂ f)⟩` of a 2-cochain `f` on `Λ_L`. -/
def boxDualCoulombEnergy (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (f : BCochain ℝ L 2) : ℝ :=
  inner ℝ (bd2ToW3 L f) (op3Inv L (bd2ToW3 L f))

/-- Exact equality `E_dual(d₂ f) = ‖f_⊥‖₂²` with the transverse Hodge projection norm squared. -/
theorem boxDualCoulombEnergy_eq_bDot_transverse (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (f : BCochain ℝ L 2) :
    boxDualCoulombEnergy L f = bDot ℝ (boxTransverseProj L f) (boxTransverseProj L f) := by
  unfold boxDualCoulombEnergy
  have hBd : bd ℝ L 2 (boxTransverseProj L f) = (bd2ToW3 L f).1.ofLp := bd2_boxTransverseProj L f
  rw [inner_w3_eq_bDot, ← hBd, bDot_bd_eq_bdAdj]; rfl

lemma boxDualCoulombEnergy_nonneg (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (f : BCochain ℝ L 2) :
    0 ≤ boxDualCoulombEnergy L f := by
  rw [boxDualCoulombEnergy_eq_bDot_transverse]; exact bDot_nonneg _

/-- Exact discrete Hodge energy splitting `‖f_∥‖₂² + E_dual(d₂ f) = ‖f‖₂²` on `Λ_L`. -/
theorem boxDualCoulombEnergy_add_long (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (f : BCochain ℝ L 2) :
    bDot ℝ (boxLongProj L f) (boxLongProj L f) + boxDualCoulombEnergy L f = bDot ℝ f f := by
  rw [boxDualCoulombEnergy_eq_bDot_transverse, ← bDot_eq_long_add_transverse]

lemma boxDualCoulombEnergy_le_bDot (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (f : BCochain ℝ L 2) :
    boxDualCoulombEnergy L f ≤ bDot ℝ f f := by
  linarith [boxDualCoulombEnergy_add_long L f, bDot_nonneg (boxLongProj L f)]

lemma boxDualCoulombEnergy_ge_inv24_bd2 (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (f : BCochain ℝ L 2) :
    (1 / 24 : ℝ) * bDot ℝ (bd ℝ L 2 f) (bd ℝ L 2 f) ≤ boxDualCoulombEnergy L f := by
  unfold boxDualCoulombEnergy
  have h := inner_op3Inv_ge L (bd2ToW3 L f)
  rwa [inner_w3_eq_bDot] at h

lemma boxDualCoulombEnergy_pos_of_bd2_ne_zero (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    {f : BCochain ℝ L 2} (hne : bd ℝ L 2 f ≠ 0) : 0 < boxDualCoulombEnergy L f := by
  have hDotPos : 0 < bDot ℝ (bd ℝ L 2 f) (bd ℝ L 2 f) := by
    by_contra hLe; push Not at hLe
    have hEq0 : bDot ℝ (bd ℝ L 2 f) (bd ℝ L 2 f) = 0 := le_antisymm hLe (bDot_nonneg _)
    apply hne; ext c
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => mul_self_nonneg _).mp hEq0 c (Finset.mem_univ c))
  linarith [boxDualCoulombEnergy_ge_inv24_bd2 L f]

theorem boxDualCoulombEnergy_eq_of_bd2_eq (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    {f₁ f₂ : BCochain ℝ L 2} (hEq : bd ℝ L 2 f₁ = bd ℝ L 2 f₂) :
    boxDualCoulombEnergy L f₁ = boxDualCoulombEnergy L f₂ := by
  have hW : bd2ToW3 L f₁ = bd2ToW3 L f₂ := Subtype.ext (by ext c; exact congrFun hEq c)
  unfold boxDualCoulombEnergy; rw [hW]

theorem boxDualCoulombEnergy_add_bd1 (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (f : BCochain ℝ L 2) (a : BCochain ℝ L 1) :
    boxDualCoulombEnergy L (f + bd ℝ L 1 a) = boxDualCoulombEnergy L f :=
  boxDualCoulombEnergy_eq_of_bd2_eq L (by rw [map_add, bd_comp_bd, add_zero])

private lemma inner_w3_smul_right' {L : Fin 4 → ℕ} (u v : W3 L) (t : ℝ) :
    inner ℝ u (t • v) = t * inner ℝ u v := by
  rw [inner_w3_eq_bDot, inner_w3_eq_bDot]; exact bDot_smul_right ℝ t u.1.ofLp v.1.ofLp

private lemma inner_w3_smul_left' {L : Fin 4 → ℕ} (u v : W3 L) (t : ℝ) :
    inner ℝ (t • u) v = t * inner ℝ u v := by
  rw [real_inner_comm, inner_w3_smul_right', real_inner_comm]

theorem boxDualCoulombEnergy_smul (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (c : ℝ)
    (f : BCochain ℝ L 2) : boxDualCoulombEnergy L (c • f) = c ^ 2 * boxDualCoulombEnergy L f := by
  have hW : bd2ToW3 L (c • f) = c • bd2ToW3 L f := Subtype.ext (by ext x; simp [bd2ToW3, map_smul])
  unfold boxDualCoulombEnergy
  rw [hW, map_smul, inner_w3_smul_left', inner_w3_smul_right']; ring

end DualCoulombEnergy

/-! ### 2. Exact Hodge–Monopole Factorization & Universal All-`β` Lower Bounds -/

section HodgeFactorization

/-- Monopole-gas hyperbolic-cosine expectation `𝔼_mon[cosh(4π² β α ⟨ρ, G₃ d₂ f⟩)]` on `Λ_L`. -/
def monopoleCoshExpect (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (β α : ℝ) (f : BCochain ℝ L 2) : ℝ :=
  (∑' ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 },
      Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        Real.cosh (4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))) /
    monopoleZ L β

/-- **Exact Finite-Box Hodge Factorization of the Free-BC 't Hooft Magnetic Loop:**
For EVERY `β > 0`, `α : ℝ`, `f : BCochain ℝ L 2`, and box `Λ_L`:
`⟨V_{α, f}⟩_{Λ_L, β} = exp(-2π² α² β E_dual(d₂ f)) * 𝔼_mon[cosh(4π² β α ⟨ρ, G₃ d₂ f⟩)]`. -/
theorem u1ThooftExpect_eq_hodge_monopole (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {β : ℝ} (hβ : 0 < β)
    (α : ℝ) (f : BCochain ℝ L 2) :
    u1ThooftExpect L β α f =
      Real.exp (-2 * Real.pi ^ 2 * α ^ 2 * β * boxDualCoulombEnergy L f) *
        monopoleCoshExpect L β α f := by
  unfold u1ThooftExpect u1ThooftZ monopoleCoshExpect
  rw [boxVillainSourceZ_div_eq L hβ f (2 * Real.pi * α),
    ← boxDualCoulombEnergy_eq_bDot_transverse L f]
  congr 1
  · congr 1; ring
  · congr 1; exact tsum_congr fun ρ => by congr 2; ring

/-- Shifted-monopole-gas representation:
`⟨V_{α, f}⟩_{Λ_L, β} = (∑'_{ρ ∈ ker d₃} exp(-2π² β ⟨ρ + α d₂ f, G₃ (ρ + α d₂ f)⟩)) / Z_mon(β)`. -/
theorem u1ThooftExpect_eq_shifted_monopole_ratio (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    {β : ℝ} (hβ : 0 < β) (α : ℝ) (f : BCochain ℝ L 2) :
    u1ThooftExpect L β α f =
      (∑' ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 },
          Real.exp (-2 * Real.pi ^ 2 * β *
            inner ℝ (intToW3 ρ + α • bd2ToW3 L f) (op3Inv L (intToW3 ρ + α • bd2ToW3 L f)))) /
        monopoleZ L β := by
  let K3 := { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 }
  let negK3 : K3 ≃ K3 :=
    { toFun := fun ρ => ⟨-ρ.1, by rw [map_neg, ρ.2, neg_zero]⟩
      invFun := fun ρ => ⟨-ρ.1, by rw [map_neg, ρ.2, neg_zero]⟩
      left_inv := fun ρ => Subtype.ext (neg_neg ρ.1)
      right_inv := fun ρ => Subtype.ext (neg_neg ρ.1) }
  have hQuad : ∀ (ρ : K3) (s : ℝ),
      inner ℝ (intToW3 ρ + s • bd2ToW3 L f) (op3Inv L (intToW3 ρ + s • bd2ToW3 L f)) =
        inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ)) +
          2 * s * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)) +
          s ^ 2 * boxDualCoulombEnergy L f := fun ρ s => by
    unfold boxDualCoulombEnergy
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_w3_smul_right', inner_w3_smul_left', inner_w3_smul_left', inner_w3_smul_right',
      ← op3Inv_isSymmetric L (bd2ToW3 L f) (intToW3 ρ), real_inner_comm (op3Inv L (bd2ToW3 L f))]
    ring
  have hTerm : ∀ (ρ : K3) (s : ℝ),
      Real.exp (-2 * Real.pi ^ 2 * β *
        inner ℝ (intToW3 ρ + s • bd2ToW3 L f) (op3Inv L (intToW3 ρ + s • bd2ToW3 L f))) =
      Real.exp (-2 * Real.pi ^ 2 * s ^ 2 * β * boxDualCoulombEnergy L f) *
        (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
          Real.exp (-4 * Real.pi ^ 2 * β * s * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))) := fun ρ s => by
    rw [hQuad ρ s, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hSumCosh : Summable (fun ρ : K3 =>
      Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        Real.cosh (4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))) :=
    (summable_monopole_cosh L hβ f (2 * Real.pi * α)).congr fun ρ => by congr 2; ring
  have hSumExpPos : Summable (fun ρ : K3 =>
      Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        Real.exp (4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))) :=
    (hSumCosh.mul_left 2).of_nonneg_of_le (fun _ => by positivity) fun ρ => by
      have hC := Real.cosh_eq (4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))
      have hE := (Real.exp_pos (-(4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))))).le
      nlinarith [(Real.exp_pos (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ)))).le]
  have hSumExpNeg : Summable (fun ρ : K3 =>
      Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        Real.exp (-4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))) :=
    (hSumCosh.mul_left 2).of_nonneg_of_le (fun _ => by positivity) fun ρ => by
      have hC := Real.cosh_eq (4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))
      have hE := (Real.exp_pos (4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))).le
      have hNeg : -4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)) =
          -(4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))) := by ring
      rw [hNeg]
      nlinarith [(Real.exp_pos (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ)))).le]
  have hSymm : (∑' ρ : K3, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        Real.exp (4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))) =
      ∑' ρ : K3, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        Real.exp (-4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))) := by
    rw [← negK3.tsum_eq]
    refine tsum_congr fun ρ => ?_
    have hNegW : intToW3 (negK3 ρ) = -intToW3 ρ := Subtype.ext (by ext c; simp [negK3, intToW3])
    rw [hNegW, map_neg, inner_neg_left, inner_neg_right, neg_neg, inner_neg_left]; congr 2; ring
  have hCoshEq : (∑' ρ : K3, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        Real.cosh (4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))) =
      ∑' ρ : K3, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        Real.exp (-4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))) := by
    have hSplit : ∀ ρ : K3, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        Real.cosh (4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))) =
        (1 / 2 : ℝ) * (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
          Real.exp (4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))) +
          Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
          Real.exp (-4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))) := fun ρ => by
      rw [Real.cosh_eq]
      have hNeg : -(4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))) =
          -4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)) := by ring
      rw [hNeg]; ring
    simp_rw [hSplit]
    rw [tsum_mul_left, hSumExpPos.tsum_add hSumExpNeg, hSymm]; ring
  rw [u1ThooftExpect_eq_hodge_monopole L hβ α f, monopoleCoshExpect, hCoshEq, ← mul_div_assoc, ← tsum_mul_left]
  congr 1; exact tsum_congr fun ρ => (hTerm ρ α).symm

/-- Monopole screening strictly enhances magnetic loops: `1 ≤ monopoleCoshExpect L β α f`. -/
theorem one_le_monopoleCoshExpect (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {β : ℝ} (hβ : 0 < β)
    (α : ℝ) (f : BCochain ℝ L 2) : 1 ≤ monopoleCoshExpect L β α f := by
  unfold monopoleCoshExpect
  rw [one_le_div (monopoleZ_pos L hβ)]
  unfold monopoleZ
  have hSumCosh : Summable (fun ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 } =>
      Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        Real.cosh (4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))) :=
    (summable_monopole_cosh L hβ f (2 * Real.pi * α)).congr fun ρ => by congr 2; ring
  exact (summable_monopole_weight L hβ).tsum_le_tsum
    (fun ρ => le_mul_of_one_le_right (Real.exp_pos _).le (by
      rw [Real.cosh_eq]
      linarith [Real.add_one_le_exp (4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))),
        Real.add_one_le_exp (-(4 * Real.pi ^ 2 * β * α * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))))])) hSumCosh

/-- **Universal All-`β` Dual-Coulomb Lower Bound for 4D Compact `U(1)` Villain 't Hooft Loops:**
For EVERY `β > 0`, `α : ℝ`, `f : BCochain ℝ L 2`, and box `Λ_L`:
`exp(-2π² α² β E_dual(d₂ f)) ≤ ⟨V_{α, f}⟩_{Λ_L, β}`. -/
theorem u1ThooftExpect_ge_exp_neg_dualCoulomb (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    {β : ℝ} (hβ : 0 < β) (α : ℝ) (f : BCochain ℝ L 2) :
    Real.exp (-2 * Real.pi ^ 2 * α ^ 2 * β * boxDualCoulombEnergy L f) ≤
      u1ThooftExpect L β α f := by
  rw [u1ThooftExpect_eq_hodge_monopole L hβ α f]
  exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_monopoleCoshExpect L hβ α f)

/-- Periodic refinement for integer surfaces `S : BCochain ℤ L 2`:
`exp(-2π² (distToInt α)² β E_dual(d₂ S)) ≤ ⟨V_{α, S}⟩_{Λ_L, β}` for EVERY `β > 0` and `α : ℝ`. -/
theorem u1ThooftExpect_ge_exp_neg_distToInt_dualCoulomb (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    {β : ℝ} (hβ : 0 < β) (α : ℝ) (S : BCochain ℤ L 2) :
    Real.exp (-2 * Real.pi ^ 2 * (distToInt α) ^ 2 * β * boxDualCoulombEnergy L (intToReal2 S)) ≤
      u1ThooftExpect L β α (intToReal2 S) := by
  rw [← u1ThooftExpect_distToInt L hβ α S]
  exact u1ThooftExpect_ge_exp_neg_dualCoulomb L hβ (distToInt α) (intToReal2 S)

end HodgeFactorization

/-! ### 3. Proved Supercritical Screening Obstructions (Sharpness of Subcriticality) -/

section SupercriticalObstructions

/-- **Wrapping Obstruction for `α ∈ (1 / 2, 1)`:**
By exact `α ↦ 1 - α` reflection symmetry on integer surfaces `S`, the naive `α²`-normalized
log-decay rate is bounded strictly below `1` at EVERY `β > 0` whenever `1 / 2 < α < 1` and
`d₂ S ≠ 0`. -/
theorem u1ThooftExpect_supercritical_wrapping_obstruction (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    {β α : ℝ} (hβ : 0 < β) (hαLo : 1 / 2 < α) (hαHi : α < 1)
    {S : BCochain ℤ L 2} (hNe : bd ℝ L 2 (intToReal2 S) ≠ 0) :
    -Real.log (u1ThooftExpect L β α (intToReal2 S)) /
        (2 * Real.pi ^ 2 * α ^ 2 * β * boxDualCoulombEnergy L (intToReal2 S)) ≤
      ((1 - α) / α) ^ 2 ∧ ((1 - α) / α) ^ 2 < 1 := by
  have hEPos : 0 < boxDualCoulombEnergy L (intToReal2 S) :=
    boxDualCoulombEnergy_pos_of_bd2_ne_zero L hNe
  have hαPos : 0 < α := by linarith
  have hDenPos : 0 < 2 * Real.pi ^ 2 * α ^ 2 * β * boxDualCoulombEnergy L (intToReal2 S) := by
    positivity
  have hLo : Real.exp (-2 * Real.pi ^ 2 * (1 - α) ^ 2 * β * boxDualCoulombEnergy L (intToReal2 S)) ≤
      u1ThooftExpect L β α (intToReal2 S) := by
    rw [← u1ThooftExpect_one_sub_alpha L hβ α S]
    exact u1ThooftExpect_ge_exp_neg_dualCoulomb L hβ (1 - α) (intToReal2 S)
  have hLog := Real.log_le_log (Real.exp_pos _) hLo
  rw [Real.log_exp] at hLog
  have hDiv : -Real.log (u1ThooftExpect L β α (intToReal2 S)) /
        (2 * Real.pi ^ 2 * α ^ 2 * β * boxDualCoulombEnergy L (intToReal2 S)) ≤
      ((1 - α) / α) ^ 2 := by
    rw [div_le_iff₀ hDenPos]
    have hEq : ((1 - α) / α) ^ 2 *
        (2 * Real.pi ^ 2 * α ^ 2 * β * boxDualCoulombEnergy L (intToReal2 S)) =
        2 * Real.pi ^ 2 * (1 - α) ^ 2 * β * boxDualCoulombEnergy L (intToReal2 S) := by
      field_simp [hαPos.ne']
    linarith
  have hLt1 : ((1 - α) / α) ^ 2 < 1 := by
    have hFrac0 : 0 < (1 - α) / α := div_pos (by linarith) hαPos
    have hFrac1 : (1 - α) / α < 1 := (div_lt_one hαPos).mpr (by linarith)
    nlinarith
  exact ⟨hDiv, hLt1⟩

/-- **Supercritical Screening Obstruction Even for `α = 1 / 3 ∈ (0, 1 / 2)`:**
For any integer surface `S₀` with `d₂ S₀ ≠ 0`, doubling the surface to `S = 2 • S₀` gives
`⟨V_{1/3, 2 S₀}⟩ = ⟨V_{1/3, S₀}⟩` while quadrupling `E_dual`, forcing the normalized log-decay
rate to be `≤ 1 / 4` at EVERY `β > 0`. Thus an unrestricted large-`β` upper bound
`⟨V_{α, S}⟩ ≤ exp(-(2π² α² β - o(β)) E_dual(d₂ S))` is false without a subcriticality hypothesis. -/
theorem u1ThooftExpect_double_surface_obstruction (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    {β : ℝ} (hβ : 0 < β) {S₀ : BCochain ℤ L 2} (hNe : bd ℝ L 2 (intToReal2 S₀) ≠ 0) :
    let S : BCochain ℤ L 2 := (2 : ℤ) • S₀;
    u1ThooftExpect L β (1 / 3) (intToReal2 S) = u1ThooftExpect L β (1 / 3) (intToReal2 S₀) ∧
    boxDualCoulombEnergy L (intToReal2 S) = 4 * boxDualCoulombEnergy L (intToReal2 S₀) ∧
    -Real.log (u1ThooftExpect L β (1 / 3) (intToReal2 S)) /
      (2 * Real.pi ^ 2 * (1 / 3 : ℝ) ^ 2 * β * boxDualCoulombEnergy L (intToReal2 S)) ≤ 1 / 4 := by
  intro S
  have hReal : intToReal2 S = (2 : ℝ) • intToReal2 S₀ := by
    ext p; simp [S, intToReal2]
  have hEqExpect : u1ThooftExpect L β (1 / 3) (intToReal2 S) =
      u1ThooftExpect L β (1 / 3) (intToReal2 S₀) := by
    rw [hReal, ← u1ThooftExpect_smul_surface L β (1 / 3) 2 (intToReal2 S₀)]
    have h23 : (2 : ℝ) * (1 / 3 : ℝ) = 1 - (1 / 3 : ℝ) := by norm_num
    rw [h23, u1ThooftExpect_one_sub_alpha L hβ (1 / 3) S₀]
  have hEqE : boxDualCoulombEnergy L (intToReal2 S) = 4 * boxDualCoulombEnergy L (intToReal2 S₀) := by
    rw [hReal, boxDualCoulombEnergy_smul]; ring
  have hEPos : 0 < boxDualCoulombEnergy L (intToReal2 S₀) :=
    boxDualCoulombEnergy_pos_of_bd2_ne_zero L hNe
  have hLo := u1ThooftExpect_ge_exp_neg_dualCoulomb L hβ (1 / 3) (intToReal2 S₀)
  have hLog := Real.log_le_log (Real.exp_pos _) hLo
  rw [Real.log_exp] at hLog
  have hDenPos : 0 < 2 * Real.pi ^ 2 * (1 / 3 : ℝ) ^ 2 * β *
      (4 * boxDualCoulombEnergy L (intToReal2 S₀)) := by positivity
  refine ⟨hEqExpect, hEqE, ?_⟩
  rw [hEqExpect, hEqE, div_le_iff₀ hDenPos]
  linarith

/-- Non-vacuous witness on `Λ_2`: the single plaquette `S₀ = boxRectSurface 2 1 1` has
nonzero coboundary `d₂ S₀ ≠ 0`, strictly positive `E_dual(d₂ S₀) > 0`, and realizes both
supercritical obstructions at every `β > 0`. -/
theorem boxRectSurface_single_plaq_bd2_ne_zero :
    bd ℝ (isoL 2) 2 (intToReal2 (boxRectSurface 2 1 1)) ≠ 0 := by
  intro hZero
  let c : BoxCell (isoL 2) 3 :=
    ⟨(⟨{0, 1, 3}, by decide⟩, fun _ => ⟨0, by dsimp [isoL]; decide⟩), fun μ hμ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hμ
      rcases hμ with rfl | rfl | rfl <;> dsimp [isoL] <;> decide⟩
  have hc := congrFun hZero c
  simp only [Pi.zero_apply, bd, LinearMap.coe_mk, AddHom.coe_mk] at hc
  have hEval : (∑ μ : Fin 4, if h : μ ∈ c.1.1.1 then
      (orientSign μ c.1.1.1 : ℝ) *
        (intToReal2 (boxRectSurface 2 1 1) (boxFacePlus c μ h) -
         intToReal2 (boxRectSurface 2 1 1) (boxFaceMinus c μ h)) else 0) = 1 := by
    rw [Fin.sum_univ_four]
    have h0 : (0 : Fin 4) ∈ c.1.1.1 := by decide
    have h1 : (1 : Fin 4) ∈ c.1.1.1 := by decide
    have h2 : (2 : Fin 4) ∉ c.1.1.1 := by decide
    have h3 : (3 : Fin 4) ∈ c.1.1.1 := by decide
    rw [dif_pos h0, dif_pos h1, dif_neg h2, dif_pos h3]
    have hs0 : (orientSign 0 c.1.1.1 : ℝ) = 1 := by unfold orientSign; norm_cast
    have hs1 : (orientSign 1 c.1.1.1 : ℝ) = -1 := by unfold orientSign; norm_cast
    have hs3 : (orientSign 3 c.1.1.1 : ℝ) = 1 := by unfold orientSign; norm_cast
    have hp0 : intToReal2 (boxRectSurface 2 1 1) (boxFacePlus c 0 h0) = 0 := by
      unfold intToReal2 boxRectSurface; simp [boxFacePlus, dir03, c]
    have hm0 : intToReal2 (boxRectSurface 2 1 1) (boxFaceMinus c 0 h0) = 0 := by
      unfold intToReal2 boxRectSurface; simp [boxFaceMinus, dir03, c]; decide
    have hp1 : intToReal2 (boxRectSurface 2 1 1) (boxFacePlus c 1 h1) = 0 := by
      unfold intToReal2 boxRectSurface boxFacePlus; simp [boxStep, c]
    have hm1 : intToReal2 (boxRectSurface 2 1 1) (boxFaceMinus c 1 h1) = 1 := by
      unfold intToReal2 boxRectSurface boxFaceMinus; simp [dir03, c]; decide
    have hp3 : intToReal2 (boxRectSurface 2 1 1) (boxFacePlus c 3 h3) = 0 := by
      unfold intToReal2 boxRectSurface; simp [boxFacePlus, dir03, c]
    have hm3 : intToReal2 (boxRectSurface 2 1 1) (boxFaceMinus c 3 h3) = 0 := by
      unfold intToReal2 boxRectSurface; simp [boxFaceMinus, dir03, c]; decide
    rw [hs0, hs1, hs3, hp0, hm0, hp1, hm1, hp3, hm3]; ring
  linarith

end SupercriticalObstructions

end
end SymmetryPhysics.LatticeGauge.U1ThooftDuality
