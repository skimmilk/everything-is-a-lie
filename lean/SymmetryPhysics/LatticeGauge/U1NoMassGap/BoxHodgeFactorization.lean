/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1NoMassGap.BoxWardIdentity
import SymmetryPhysics.LatticeGauge.U1Coulomb.MonopoleFactorization

/-!
# Discrete Hodge Projections & Exact Real-Source Tree-Gauge Factorization on `Λ_L`

Constructs the orthogonal discrete Hodge splitting of real 2-cochains on the contractible
free-boundary 4D box `Λ_L` (`H²(Λ_L; ℤ) = H³(Λ_L; ℤ) = 0`) and proves the exact tree-gauge
Hodge factorization of the real-source Villain partition function `boxVillainSourceZ L β f ε`:

1. **Discrete Orthogonal Hodge Projections (`boxTransverseProj`, `boxLongProj`):**
   `f = f_∥ + f_⊥` with `⟨f_∥, f_⊥⟩ = 0`, `‖f‖₂² = ‖f_∥‖₂² + ‖f_⊥‖₂²`,
   `boxTransverseProj L (bd ℝ L 1 a) = 0`, `boxLongProj L (bdAdj ℝ L 2 ω) = 0`, and
   `⟨ρ, G₃ (d₂ f)⟩ = ⟨n, f_⊥⟩` whenever `d₂ n = ρ`.
2. **Monopole Partition Function & Quadratic Moment:**
   `monopoleZ L β > 0`, `monopoleQuadMoment L β f ≥ 0`, and `summable_monopole_cosh`.
3. **Exact Source-Perturbed Factorization (`boxVillainSourceZ_div_eq`):**
   `Z_Λ(ε f) / Z_Λ(0) = exp(-(β / 2) ε² ‖f_⊥‖₂²) * (∑'_{ρ ∈ K3} e^{-2π² β ⟨ρ, G₃ ρ⟩} cosh(2π β ε ⟨ρ, G₃ d₂ f⟩)) / Z_mon`.
-/

open scoped Real ENNReal BigOperators Topology
open MeasureTheory

namespace SymmetryPhysics.LatticeGauge.U1NoMassGap

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Coulomb SymmetryPhysics.LatticeGauge.U1Deconfinement

noncomputable section

/-! ### 1. Orthogonal Hodge Projections `f_⊥` and `f_∥` on `Λ_L` -/

section HodgeProjections

/-- Closed 3-cochain `d₂ f ∈ W3 L` associated to any real 2-cochain `f : BCochain ℝ L 2`. -/
def bd2ToW3 (L : Fin 4 → ℕ) (f : BCochain ℝ L 2) : W3 L :=
  ⟨WithLp.toLp 2 (bd ℝ L 2 f), bd_comp_bd ℝ L 2 f⟩

/-- Transverse (coclosed) orthogonal Hodge projection `f_⊥ := d₂* G₃ (d₂ f)` on `Λ_L`. -/
def boxTransverseProj (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (f : BCochain ℝ L 2) : BCochain ℝ L 2 :=
  bdAdj ℝ L 2 (op3Inv L (bd2ToW3 L f)).1.ofLp

/-- Longitudinal (exact) orthogonal Hodge projection `f_∥ := f - f_⊥` on `Λ_L`. -/
def boxLongProj (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (f : BCochain ℝ L 2) : BCochain ℝ L 2 :=
  f - boxTransverseProj L f

lemma bd2_boxTransverseProj (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (f : BCochain ℝ L 2) :
    bd ℝ L 2 (boxTransverseProj L f) = bd ℝ L 2 f :=
  congrArg (fun X : W3 L => X.1.ofLp)
    (symmPosDefInv_apply_left (op3_isSymmetric L) (fun _ h => op3_posDef L h) (bd2ToW3 L f))

lemma bdAdj1_boxTransverseProj (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (f : BCochain ℝ L 2) :
    bdAdj ℝ L 1 (boxTransverseProj L f) = 0 :=
  bdAdj_comp_bdAdj ℝ _

lemma bd2_boxLongProj (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (f : BCochain ℝ L 2) :
    bd ℝ L 2 (boxLongProj L f) = 0 := by
  unfold boxLongProj; rw [map_sub, bd2_boxTransverseProj, sub_self]

lemma boxTransverseProj_bd1 (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (a : BCochain ℝ L 1) :
    boxTransverseProj L (bd ℝ L 1 a) = 0 := by
  have h0 : bd2ToW3 L (bd ℝ L 1 a) = 0 := Subtype.ext (by ext c; simp [bd2ToW3, bd_comp_bd])
  unfold boxTransverseProj; rw [h0, map_zero]; exact map_zero _

lemma boxLongProj_bd1 (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (a : BCochain ℝ L 1) :
    boxLongProj L (bd ℝ L 1 a) = bd ℝ L 1 a := by
  unfold boxLongProj; rw [boxTransverseProj_bd1, sub_zero]

lemma bDot_boxLongProj_boxTransverseProj (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (f : BCochain ℝ L 2) :
    bDot ℝ (boxLongProj L f) (boxTransverseProj L f) = 0 := by
  have hEx : bd ℝ L 1 (poincareH ℝ L 1 (boxLongProj L f)) = boxLongProj L f :=
    bd_poincareH_of_closed ℝ L (bd2_boxLongProj L f)
  rw [← hEx, bDot_bd_eq_bdAdj, bdAdj1_boxTransverseProj]; unfold bDot; simp

lemma bDot_eq_long_add_transverse (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (f : BCochain ℝ L 2) :
    bDot ℝ f f =
      bDot ℝ (boxLongProj L f) (boxLongProj L f) +
        bDot ℝ (boxTransverseProj L f) (boxTransverseProj L f) := by
  have hSplit : f = boxLongProj L f + boxTransverseProj L f := by unfold boxLongProj; abel
  conv_lhs => rw [hSplit]
  rw [bDot_add_left, bDot_add_right, bDot_add_right, bDot_boxLongProj_boxTransverseProj,
    bDot_comm ℝ (boxTransverseProj L f) (boxLongProj L f), bDot_boxLongProj_boxTransverseProj]; ring

lemma boxLongProj_bdAdj2 (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (ω : BCochain ℝ L 3) :
    boxLongProj L (bdAdj ℝ L 2 ω) = 0 := by
  have hEx : bd ℝ L 1 (poincareH ℝ L 1 (boxLongProj L (bdAdj ℝ L 2 ω))) = boxLongProj L (bdAdj ℝ L 2 ω) :=
    bd_poincareH_of_closed ℝ L (bd2_boxLongProj L _)
  have hDot0 : bDot ℝ (boxLongProj L (bdAdj ℝ L 2 ω)) (boxLongProj L (bdAdj ℝ L 2 ω)) = 0 := by
    have h1 : bDot ℝ (boxLongProj L (bdAdj ℝ L 2 ω)) (bdAdj ℝ L 2 ω) = 0 := by
      rw [← hEx, bDot_bd_eq_bdAdj, bdAdj_comp_bdAdj]; unfold bDot; simp
    have h2 := bDot_boxLongProj_boxTransverseProj L (bdAdj ℝ L 2 ω)
    have h3 : bDot ℝ (boxLongProj L (bdAdj ℝ L 2 ω)) (boxLongProj L (bdAdj ℝ L 2 ω)) =
        bDot ℝ (boxLongProj L (bdAdj ℝ L 2 ω)) (bdAdj ℝ L 2 ω) -
        bDot ℝ (boxLongProj L (bdAdj ℝ L 2 ω)) (boxTransverseProj L (bdAdj ℝ L 2 ω)) := by
      unfold boxLongProj bDot; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    linarith
  ext p
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => mul_self_nonneg _).mp hDot0 p (Finset.mem_univ p))

lemma boxTransverseProj_bdAdj2 (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (ω : BCochain ℝ L 3) :
    boxTransverseProj L (bdAdj ℝ L 2 ω) = bdAdj ℝ L 2 ω := by
  have h := boxLongProj_bdAdj2 L ω; unfold boxLongProj at h; exact (sub_eq_zero.mp h).symm

/-- Exact pairing identity `⟨ρ, G₃ (d₂ f)⟩ = ⟨n, f_⊥⟩` for every integer 2-cochain `n` with `d₂ n = ρ`. -/
theorem inner_intToW3_op3Inv_bd2_eq_bDot_transverse (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (f : BCochain ℝ L 2) (ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 })
    (n : BCochain ℤ L 2) (hn : bd ℤ L 2 n = ρ.1) :
    inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)) =
      bDot ℝ (fun p => (n p : ℝ)) (boxTransverseProj L f) := by
  have hdn : bd ℝ L 2 (fun p => (n p : ℝ)) = (intToW3 ρ).1.ofLp := by
    ext c; have h := congrFun hn c; simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, intToW3, Int.cast_id] at h ⊢
    have hCast : (∑ μ : Fin 4, if hμ : μ ∈ c.1.1.1 then (orientSign μ c.1.1.1 : ℝ) *
        ((n (boxFacePlus c μ hμ) : ℝ) - (n (boxFaceMinus c μ hμ) : ℝ)) else 0) =
        ((∑ μ : Fin 4, if hμ : μ ∈ c.1.1.1 then orientSign μ c.1.1.1 *
          (n (boxFacePlus c μ hμ) - n (boxFaceMinus c μ hμ)) else 0 : ℤ) : ℝ) := by
      rw [Int.cast_sum]; refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> push_cast <;> ring
    rw [hCast, h]
  rw [inner_w3_eq_bDot, ← hdn, bDot_bd_eq_bdAdj]; rfl

end HodgeProjections

/-! ### 2. Monopole Partition Function, Quadratic Moment & Exact Real-Source Factorization -/

section RealSourceFactorization

/-- Monopole partition function `Z_mon(Λ_L, β) = ∑'_{ρ ∈ ker d₃} exp(-2π² β ⟨ρ, G₃ ρ⟩)`. -/
def monopoleZ (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (β : ℝ) : ℝ :=
  ∑' ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 },
    Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ)))

lemma monopoleZ_pos (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {β : ℝ} (hβ : 0 < β) :
    0 < monopoleZ L β :=
  lt_of_lt_of_le (Real.exp_pos _) ((summable_monopole_weight L hβ).le_tsum ⟨0, map_zero _⟩ fun _ _ => (Real.exp_pos _).le)

/-- Monopole quadratic moment `𝔼_mon[⟨ρ, G₃ d₂ f⟩²]` on `Λ_L`. -/
def monopoleQuadMoment (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (β : ℝ) (f : BCochain ℝ L 2) : ℝ :=
  (∑' ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 },
      Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        (inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))) ^ 2) / monopoleZ L β

lemma monopoleQuadMoment_nonneg (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {β : ℝ} (hβ : 0 < β)
    (f : BCochain ℝ L 2) : 0 ≤ monopoleQuadMoment L β f :=
  div_nonneg (tsum_nonneg fun _ => by positivity) (monopoleZ_pos L hβ).le

/-- Cauchy–Schwarz bound `⟨ρ, G₃ d₂ f⟩² ≤ ⟨ρ, G₃ ρ⟩ * ‖f_⊥‖₂²`. -/
lemma inner_op3Inv_bd2_sq_le (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (f : BCochain ℝ L 2)
    (ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 }) :
    (inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))) ^ 2 ≤
      inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ)) *
        bDot ℝ (boxTransverseProj L f) (boxTransverseProj L f) := by
  let yρ : BCochain ℝ L 2 := bdAdj ℝ L 2 (op3Inv L (intToW3 ρ)).1.ofLp
  have hdy : bd ℝ L 2 yρ = (intToW3 ρ).1.ofLp :=
    congrArg (fun X : W3 L => X.1.ofLp)
      (symmPosDefInv_apply_left (op3_isSymmetric L) (fun _ h => op3_posDef L h) (intToW3 ρ))
  have hyDot : bDot ℝ yρ yρ = inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ)) := by
    rw [← op3Inv_isSymmetric L, inner_w3_eq_bDot, bDot_comm, ← hdy]
    exact (bDot_bd_eq_bdAdj ℝ yρ (op3Inv L (intToW3 ρ)).1.ofLp).symm.trans (bDot_comm _ _ _)
  have hPair : inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)) = bDot ℝ yρ (boxTransverseProj L f) := by
    rw [inner_w3_eq_bDot, ← hdy, bDot_bd_eq_bdAdj]; rfl
  rw [hPair, ← hyDot]
  unfold bDot
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BoxCell L 2)) yρ (boxTransverseProj L f)
  simpa only [sq] using hCS

lemma summable_monopole_cosh (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {β : ℝ} (hβ : 0 < β)
    (f : BCochain ℝ L 2) (ε : ℝ) :
    Summable (fun ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 } =>
      Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        Real.cosh (2 * Real.pi * β * ε * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))) := by
  let C := Real.exp (β * ε ^ 2 * bDot ℝ (boxTransverseProj L f) (boxTransverseProj L f))
  refine ((summable_monopole_weight L (half_pos hβ)).mul_left C).of_nonneg_of_le
    (fun _ => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le) fun ρ => ?_
  have hCosh : Real.cosh (2 * Real.pi * β * ε * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))) ≤
      Real.exp (|2 * Real.pi * β * ε * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))|) := by
    rw [Real.cosh_eq]
    have h1 := Real.exp_le_exp.mpr (le_abs_self (2 * Real.pi * β * ε * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))))
    have h2 := Real.exp_le_exp.mpr (neg_le_abs (2 * Real.pi * β * ε * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))))
    linarith
  have hAMGM : |2 * Real.pi * β * ε * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))| ≤
      Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ)) +
        β * ε ^ 2 * bDot ℝ (boxTransverseProj L f) (boxTransverseProj L f) := by
    set X := 2 * Real.pi * β * ε * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))
    set A := Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))
    set B := β * ε ^ 2 * bDot ℝ (boxTransverseProj L f) (boxTransverseProj L f)
    have hA0 : 0 ≤ A := mul_nonneg (by positivity) ((mul_nonneg (by norm_num) (real_inner_self_nonneg (x := intToW3 ρ))).trans (inner_op3Inv_ge L _))
    have hB0 : 0 ≤ B := mul_nonneg (by positivity) (bDot_nonneg _)
    have hSq : |X| ^ 2 ≤ (A + B) ^ 2 := by
      rw [sq_abs]
      have h1 : X ^ 2 = (4 * Real.pi ^ 2 * β ^ 2 * ε ^ 2) * (inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))) ^ 2 := by
        dsimp only [X]; ring
      have h2 : (4 * Real.pi ^ 2 * β ^ 2 * ε ^ 2) *
          (inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ)) * bDot ℝ (boxTransverseProj L f) (boxTransverseProj L f)) = 4 * A * B := by
        dsimp only [A, B]; ring
      calc X ^ 2 ≤ 4 * A * B := by rw [h1, ← h2]; exact mul_le_mul_of_nonneg_left (inner_op3Inv_bd2_sq_le L f ρ) (by positivity)
        _ ≤ (A + B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
    exact le_of_sq_le_sq hSq (add_nonneg hA0 hB0)
  calc _ ≤ Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
          Real.exp (Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ)) +
            β * ε ^ 2 * bDot ℝ (boxTransverseProj L f) (boxTransverseProj L f)) :=
        mul_le_mul_of_nonneg_left (hCosh.trans (Real.exp_le_exp.mpr hAMGM)) (Real.exp_pos _).le
    _ = C * Real.exp (-2 * Real.pi ^ 2 * (β / 2) * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) := by
        dsimp only [C]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

private lemma free1MeasEquiv_apply' (L : Fin 4 → ℕ)
    (x : { e : BoxCell L 1 // ¬ isTreeEdge e } → ℝ) (e : BoxCell L 1) :
    (free1MeasEquiv L x).1.ofLp e = if h : isTreeEdge e then 0 else x ⟨e, h⟩ := rfl

/-- **Exact Tree-Gauge Hodge Factorization of `boxVillainSourceZ L β f ε / boxVillainZ L β`:**
For EVERY `β > 0`, box `Λ_L`, real 2-form `f`, and `ε : ℝ`:
`Z_Λ(ε f) / Z_Λ(0) = exp(-(β / 2) ε² ‖f_⊥‖₂²) * (∑'_{ρ ∈ K3} e^{-2π² β ⟨ρ, G₃ ρ⟩} cosh(2π β ε ⟨ρ, G₃ d₂ f⟩)) / Z_mon`. -/
theorem boxVillainSourceZ_div_eq (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {β : ℝ} (hβ : 0 < β)
    (f : BCochain ℝ L 2) (ε : ℝ) :
    boxVillainSourceZ L β f ε / boxVillainZ L β =
      Real.exp (-(β / 2) * ε ^ 2 * bDot ℝ (boxTransverseProj L f) (boxTransverseProj L f)) *
        ((∑' ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 },
            Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
              Real.cosh (2 * Real.pi * β * ε * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))) /
          monopoleZ L β) := by
  let Efree := { e : BoxCell L 1 // ¬ isTreeEdge e }
  let K3 := { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 }
  let fperp := boxTransverseProj L f
  let gauss0 : ℝ := ∫ w : Free1 L, Real.exp (-(β / 2) * inner ℝ w (freeOp1 L w))
  have hGaussPos : 0 < gauss0 := (integrable_free1_gaussian L hβ).2
  have hFactor : ∀ (s : ℝ),
      boxVillainSourceZ L β f s =
      ((1 / (2 * Real.pi)) ^ Fintype.card Efree : ℝ) *
        (Real.exp (-(β / 2) * s ^ 2 * bDot ℝ fperp fperp) *
          (∑' ρ : K3, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
            Real.exp (2 * Real.pi * β * s * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))) * gauss0) := fun s => by
    have hInv : ∀ (χ : BoxCell L 0 → U1) (A : BoxConfig4D L),
        boxVillainSourceWeight L β f s (boxGaugeAct L χ A) = boxVillainSourceWeight L β f s A := fun χ A =>
      Finset.prod_congr rfl fun p _ => by rw [boxPlaqAngle_gaugeAct]
    have hCont : Continuous (boxVillainSourceWeight L β f s) :=
      continuous_finsetProd _ fun q _ => (continuous_villainWeightU1 hβ).comp
        ((continuous_boxPlaqAngle L q).add continuous_const)
    unfold boxVillainSourceZ
    rw [integral_boxConfig_eq_free L (boxVillainSourceWeight L β f s) hInv
      (hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    let liftA (A : BoxFreeConfig4D L) : Efree → ℝ := fun e => (AddCircle.equivIco (2 * Real.pi) 0 (A e) : ℝ)
    let F_ρ (ρ : K3) (x : Efree → ℝ) : ℝ :=
      let u := free1MeasEquiv L x
      let nρ : BCochain ℝ L 2 := fun p => (poincareH ℤ L 2 ρ.1 p : ℝ)
      Real.exp (-(β / 2) * bDot ℝ (bd ℝ L 1 u.1.ofLp + s • f - (2 * Real.pi) • nρ)
        (bd ℝ L 1 u.1.ofLp + s • f - (2 * Real.pi) • nρ))
    have hFρ_eq : ∀ (ρ : K3) (x : Efree → ℝ),
        let nρ : BCochain ℝ L 2 := fun p => (poincareH ℤ L 2 ρ.1 p : ℝ)
        let yρ : BCochain ℝ L 2 := bdAdj ℝ L 2 (op3Inv L (intToW3 ρ)).1.ofLp
        let Aρ : Free1 L := ⟨WithLp.toLp 2 (poincareH ℝ L 1 (s • f - (2 * Real.pi) • nρ - (s • fperp - (2 * Real.pi) • yρ))),
          fun e he => poincareH_one_eq_zero_on_tree ℝ L _ he⟩
        let w : Free1 L := free1MeasEquiv L x + Aρ
        F_ρ ρ x = (Real.exp (-(β / 2) * s ^ 2 * bDot ℝ fperp fperp) *
            (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
              Real.exp (2 * Real.pi * β * s * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))))) *
          Real.exp (-(β / 2) * inner ℝ w (freeOp1 L w)) := fun ρ x => by
      dsimp only [F_ρ]
      let nρ : BCochain ℝ L 2 := fun p => (poincareH ℤ L 2 ρ.1 p : ℝ)
      let yρ : BCochain ℝ L 2 := bdAdj ℝ L 2 (op3Inv L (intToW3 ρ)).1.ofLp
      let Aρ : Free1 L := ⟨WithLp.toLp 2 (poincareH ℝ L 1 (s • f - (2 * Real.pi) • nρ - (s • fperp - (2 * Real.pi) • yρ))),
        fun e he => poincareH_one_eq_zero_on_tree ℝ L _ he⟩
      let w : Free1 L := free1MeasEquiv L x + Aρ
      have hdn : bd ℝ L 2 nρ = (intToW3 ρ).1.ofLp := by
        have h1 := bd_poincareH_of_closed ℤ L ρ.2
        ext c; have h := congrFun h1 c; simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, nρ, intToW3] at h ⊢
        have hCast : (∑ μ : Fin 4, if hμ : μ ∈ c.1.1.1 then (orientSign μ c.1.1.1 : ℝ) *
            ((poincareH ℤ L 2 ρ.1 (boxFacePlus c μ hμ) : ℝ) - (poincareH ℤ L 2 ρ.1 (boxFaceMinus c μ hμ) : ℝ)) else 0) =
            ((∑ μ : Fin 4, if hμ : μ ∈ c.1.1.1 then orientSign μ c.1.1.1 *
              (poincareH ℤ L 2 ρ.1 (boxFacePlus c μ hμ) - poincareH ℤ L 2 ρ.1 (boxFaceMinus c μ hμ)) else 0 : ℤ) : ℝ) := by
          rw [Int.cast_sum]; refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> push_cast <;> ring
        exact hCast.trans (congrArg (Int.cast : ℤ → ℝ) h)
      have hdy : bd ℝ L 2 yρ = (intToW3 ρ).1.ofLp :=
        congrArg (fun X : W3 L => X.1.ofLp)
          (symmPosDefInv_apply_left (op3_isSymmetric L) (fun _ h => op3_posDef L h) (intToW3 ρ))
      have hdA : bd ℝ L 1 Aρ.1.ofLp = s • f - (2 * Real.pi) • nρ - (s • fperp - (2 * Real.pi) • yρ) :=
        bd_poincareH_of_closed ℝ L (by
          dsimp only [fperp]
          rw [map_sub, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
            hdn, hdy, bd2_boxTransverseProj]
          abel)
      have hShift : bd ℝ L 1 (free1MeasEquiv L x).1.ofLp + s • f - (2 * Real.pi) • nρ =
          bd ℝ L 1 w.1.ofLp + (s • fperp - (2 * Real.pi) • yρ) := by
        have hw : bd ℝ L 1 w.1.ofLp = bd ℝ L 1 (free1MeasEquiv L x).1.ofLp + bd ℝ L 1 Aρ.1.ofLp := map_add _ _ _
        rw [hw, hdA]; ext p; simp; ring
      have hOrth : bDot ℝ (bd ℝ L 1 w.1.ofLp) (s • fperp - (2 * Real.pi) • yρ) = 0 := by
        rw [bDot_bd_eq_bdAdj, map_sub, map_smul, map_smul, bdAdj1_boxTransverseProj,
          show bdAdj ℝ L 1 yρ = 0 from bdAdj_comp_bdAdj ℝ _, smul_zero, smul_zero, sub_self]; unfold bDot; simp
      have hyDot : bDot ℝ yρ yρ = inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ)) := by
        rw [← op3Inv_isSymmetric L, inner_w3_eq_bDot, bDot_comm, ← hdy]
        exact (bDot_bd_eq_bdAdj ℝ yρ (op3Inv L (intToW3 ρ)).1.ofLp).symm.trans (bDot_comm _ _ _)
      have hyfDot : bDot ℝ yρ fperp = inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)) := by
        rw [inner_w3_eq_bDot, ← hdy, bDot_bd_eq_bdAdj]; rfl
      have hNorm : bDot ℝ (bd ℝ L 1 (free1MeasEquiv L x).1.ofLp + s • f - (2 * Real.pi) • nρ)
          (bd ℝ L 1 (free1MeasEquiv L x).1.ofLp + s • f - (2 * Real.pi) • nρ) =
          inner ℝ w (freeOp1 L w) + s ^ 2 * bDot ℝ fperp fperp -
            4 * Real.pi * s * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)) +
            4 * Real.pi ^ 2 * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ)) := by
        rw [hShift, inner_freeOp1_eq_bDot_bd, bDot_add_left, bDot_add_right, bDot_add_right, hOrth,
          bDot_comm ℝ (s • fperp - (2 * Real.pi) • yρ) _, hOrth]
        have hSub : bDot ℝ (s • fperp - (2 * Real.pi) • yρ) (s • fperp - (2 * Real.pi) • yρ) =
            s ^ 2 * bDot ℝ fperp fperp - 4 * Real.pi * s * bDot ℝ yρ fperp + 4 * Real.pi ^ 2 * bDot ℝ yρ yρ := by
          unfold bDot; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hPt : ∀ p, (s * fperp p - 2 * Real.pi * yρ p) * (s * fperp p - 2 * Real.pi * yρ p) =
              s ^ 2 * (fperp p * fperp p) - 4 * Real.pi * s * (yρ p * fperp p) + 4 * Real.pi ^ 2 * (yρ p * yρ p) := fun _ => by ring
          simp_rw [hPt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hSub, hyDot, hyfDot]; ring
      rw [hNorm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hFρ_int : ∀ ρ : K3, Continuous (F_ρ ρ) ∧ Integrable (F_ρ ρ) volume ∧
        (∫ x : Efree → ℝ, F_ρ ρ x) =
          (Real.exp (-(β / 2) * s ^ 2 * bDot ℝ fperp fperp) *
            (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
              Real.exp (2 * Real.pi * β * s * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))))) * gauss0 := fun ρ => by
      let nρ : BCochain ℝ L 2 := fun p => (poincareH ℤ L 2 ρ.1 p : ℝ)
      let yρ : BCochain ℝ L 2 := bdAdj ℝ L 2 (op3Inv L (intToW3 ρ)).1.ofLp
      let Aρ : Free1 L := ⟨WithLp.toLp 2 (poincareH ℝ L 1 (s • f - (2 * Real.pi) • nρ - (s • fperp - (2 * Real.pi) • yρ))),
        fun e he => poincareH_one_eq_zero_on_tree ℝ L _ he⟩
      let eqv := (free1MeasEquiv L).trans (MeasurableEquiv.addRight Aρ)
      have hMP : MeasurePreserving eqv volume volume :=
        (measurePreserving_add_right volume Aρ).comp (measurePreserving_free1MeasEquiv L)
      let cρ := Real.exp (-(β / 2) * s ^ 2 * bDot ℝ fperp fperp) *
        (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
          Real.exp (2 * Real.pi * β * s * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))))
      have hFeq : F_ρ ρ = fun x => cρ * Real.exp (-(β / 2) * inner ℝ (eqv x) (freeOp1 L (eqv x))) :=
        funext fun x => hFρ_eq ρ x
      rw [hFeq]
      have hU : Continuous (fun x : Efree → ℝ => free1MeasEquiv L x + Aρ) :=
        ((free1LinearIsometry L).continuous.comp (EuclideanSpace.equiv Efree ℝ).symm.continuous).add continuous_const
      refine ⟨continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          (hU.inner ((freeOp1 L).continuous_of_finiteDimensional.comp hU)))),
        ((hMP.integrable_comp_emb eqv.measurableEmbedding).mpr (integrable_free1_gaussian L hβ).1).const_mul cρ, ?_⟩
      rw [integral_const_mul]
      exact congrArg (cρ * ·) (hMP.integral_comp' (g := fun w : Free1 L => Real.exp (-(β / 2) * inner ℝ w (freeOp1 L w))))
    have hShiftDiff : ∀ (A : BoxFreeConfig4D L) (ρ : K3) (g : Efree → ℤ),
        let a : BCochain ℝ L 1 := (free1MeasEquiv L (liftA A)).1.ofLp
        let n : BCochain ℤ L 2 := poincareH ℤ L 2 ρ.1 + bd ℤ L 1 (fun e => if h : isTreeEdge e then 0 else -g ⟨e, h⟩)
        bd ℝ L 1 (free1MeasEquiv L (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))).1.ofLp + s • f -
          (2 * Real.pi) • (fun q => (poincareH ℤ L 2 ρ.1 q : ℝ)) =
        bd ℝ L 1 a + s • f - (2 * Real.pi) • (fun q => (n q : ℝ)) := fun A ρ g => by
      dsimp only
      let gExt : BCochain ℤ L 1 := fun e => if h : isTreeEdge e then 0 else g ⟨e, h⟩
      have huEq : (free1MeasEquiv L (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))).1.ofLp =
          (free1MeasEquiv L (liftA A)).1.ofLp + (2 * Real.pi) • fun e => (gExt e : ℝ) := by
        ext e; dsimp only [gExt]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, free1MeasEquiv_apply']
        by_cases he : isTreeEdge e <;> simp [he]
      have hEqN : (fun q => ((poincareH ℤ L 2 ρ.1 + bd ℤ L 1 (fun e => if h : isTreeEdge e then 0 else -g ⟨e, h⟩)) q : ℝ)) =
          (fun q => (poincareH ℤ L 2 ρ.1 q : ℝ)) - bd ℝ L 1 (fun e => (gExt e : ℝ)) := by
        ext q
        simp only [Pi.add_apply, Pi.sub_apply, Int.cast_add, bd, LinearMap.coe_mk, AddHom.coe_mk, gExt, Int.cast_sum]
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
        refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> push_cast <;> ring
      rw [huEq, hEqN, map_add, map_smul]; ext q; simp; ring
    have hPt : ∀ A : BoxFreeConfig4D L,
        boxVillainSourceWeight L β f s (extendTreeZero A) =
        ∑' ρ : K3, ∑' g : Efree → ℤ, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ)) := fun A => by
      let a : BCochain ℝ L 1 := (free1MeasEquiv L (liftA A)).1.ofLp
      have hPlaq : ∀ p : BoxCell L 2,
          boxPlaqAngle L (extendTreeZero A) p + ((s * f p : ℝ) : U1) = ((bd ℝ L 1 a p + s * f p : ℝ) : U1) := fun p => by
        rw [QuotientAddGroup.mk_add]; congr 1
        unfold boxPlaqAngle bd; simp only [LinearMap.coe_mk, AddHom.coe_mk, QuotientAddGroup.mk_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs with hμ
        · have hEdge : ∀ e : BoxCell L 1, extendTreeZero A e = ((a e : ℝ) : U1) := fun e => by
            dsimp only [extendTreeZero, a, liftA]; rw [free1MeasEquiv_apply']
            by_cases he : isTreeEdge e
            · simp [he]
            · simp only [he, ↓reduceDIte]
              exact ((AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply (A ⟨e, he⟩)).symm
          rw [hEdge, hEdge, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
        · rfl
      have hV : boxVillainSourceWeight L β f s (extendTreeZero A) =
          ∑' n : BCochain ℤ L 2, Real.exp (-(β / 2) * bDot ℝ (bd ℝ L 1 a + s • f - (2 * Real.pi) • fun p => (n p : ℝ))
            (bd ℝ L 1 a + s • f - (2 * Real.pi) • fun p => (n p : ℝ))) := by
        unfold boxVillainSourceWeight
        have hEach : ∀ p : BoxCell L 2,
            (villainWeightU1 β (boxPlaqAngle L (extendTreeZero A) p + ((s * f p : ℝ) : U1)) : ℂ) =
            ∑' n : ℤ, (Real.exp (-(β / 2) * (bd ℝ L 1 a p + s * f p - 2 * Real.pi * (n : ℝ)) ^ 2) : ℂ) := fun p => by
          rw [hPlaq p, villainWeightU1_coe, villainWeight, Complex.ofReal_tsum]
        have hC : ((∏ p : BoxCell L 2, villainWeightU1 β (boxPlaqAngle L (extendTreeZero A) p + ((s * f p : ℝ) : U1)) : ℝ) : ℂ) =
            ((∑' n : BCochain ℤ L 2, Real.exp (-(β / 2) * bDot ℝ (bd ℝ L 1 a + s • f - (2 * Real.pi) • fun p => (n p : ℝ))
              (bd ℝ L 1 a + s • f - (2 * Real.pi) • fun p => (n p : ℝ))) : ℝ) : ℂ) := by
          rw [Complex.ofReal_prod]; simp_rw [hEach]
          rw [(prod_tsum_eq_tsum_pi_int (fun p n => (Real.exp (-(β / 2) * (bd ℝ L 1 a p + s * f p - 2 * Real.pi * (n : ℝ)) ^ 2) : ℂ))
            (fun p => (summable_villainWeight hβ (bd ℝ L 1 a p + s * f p)).congr fun n => by
              rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])).2, Complex.ofReal_tsum]
          refine tsum_congr fun n => ?_
          rw [← Complex.ofReal_prod, ← Real.exp_sum]; congr 2
          unfold bDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        exact Complex.ofReal_injective hC
      rw [hV]
      let gEquiv : (Efree → ℤ) ≃ { g : BCochain ℤ L 1 // ∀ e, isTreeEdge e → g e = 0 } :=
        ⟨fun g => ⟨fun e => if h : isTreeEdge e then 0 else -g ⟨e, h⟩, fun e he => by simp [he]⟩,
         fun g e => -g.1 e.1, fun g => funext fun ⟨e, he⟩ => by simp [he],
         fun g => Subtype.ext (funext fun e => by by_cases he : isTreeEdge e; (simp [he, g.2 e he]); simp [he])⟩
      let eqN : K3 × (Efree → ℤ) ≃ BCochain ℤ L 2 :=
        (Equiv.prodCongr (Equiv.refl K3) gEquiv).trans (box2DecompEquiv ℤ L)
      have hTermEq : ∀ p : K3 × (Efree → ℤ),
          Real.exp (-(β / 2) * bDot ℝ (bd ℝ L 1 a + s • f - (2 * Real.pi) • fun q => (eqN p q : ℝ))
            (bd ℝ L 1 a + s • f - (2 * Real.pi) • fun q => (eqN p q : ℝ))) =
          F_ρ p.1 (fun e => liftA A e + 2 * Real.pi * (p.2 e : ℝ)) := fun ⟨ρ, g⟩ => by
        dsimp only [F_ρ]; rw [hShiftDiff A ρ g]; rfl
      have hSumAllN : Summable (fun n : BCochain ℤ L 2 =>
          Real.exp (-(β / 2) * bDot ℝ (bd ℝ L 1 a + s • f - (2 * Real.pi) • fun q => (n q : ℝ))
            (bd ℝ L 1 a + s • f - (2 * Real.pi) • fun q => (n q : ℝ)))) := by
        have h := (prod_tsum_eq_tsum_pi_int (fun p n => (Real.exp (-(β / 2) * (bd ℝ L 1 a p + s * f p - 2 * Real.pi * (n : ℝ)) ^ 2) : ℂ))
          (fun p => (summable_villainWeight hβ (bd ℝ L 1 a p + s * f p)).congr fun n => by
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])).1
        refine h.congr fun n => ?_
        rw [show (∏ p : BoxCell L 2, ‖(Real.exp (-(β / 2) * (bd ℝ L 1 a p + s * f p - 2 * Real.pi * (n p : ℝ)) ^ 2) : ℂ)‖) =
            ∏ p : BoxCell L 2, Real.exp (-(β / 2) * (bd ℝ L 1 a p + s * f p - 2 * Real.pi * (n p : ℝ)) ^ 2) from
            Finset.prod_congr rfl fun p _ => by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le], ← Real.exp_sum]
        congr 1; unfold bDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hSumProd : Summable (fun p : K3 × (Efree → ℤ) => F_ρ p.1 (fun e => liftA A e + 2 * Real.pi * (p.2 e : ℝ))) :=
        (hSumAllN.comp_injective eqN.injective).congr hTermEq
      rw [← eqN.tsum_eq]; simp_rw [hTermEq]
      exact hSumProd.tsum_prod' fun ρ => hSumProd.comp_injective fun _ _ h => (Prod.mk.inj h).2
    simp_rw [hPt]
    have hLiftMeas : Measurable liftA :=
      measurable_pi_lambda _ fun e => (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable).comp (measurable_pi_apply e)
    have hSwap : (∫ A : BoxFreeConfig4D L, (∑' ρ : K3, ∑' g : Efree → ℤ, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))) ∂(μBoxFree4D L)) =
        ∑' ρ : K3, ∫ A : BoxFreeConfig4D L, (∑' g : Efree → ℤ, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))) ∂(μBoxFree4D L) := by
      have hEachPos : ∀ (ρ : K3) (x : Efree → ℝ), 0 ≤ F_ρ ρ x := fun _ _ => (Real.exp_pos _).le
      have hEachInt : ∀ ρ : K3,
          (∫⁻ A : BoxFreeConfig4D L, ‖∑' g : Efree → ℤ, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))‖ₑ ∂(μBoxFree4D L)) ≤
          ENNReal.ofReal (((1 / (2 * Real.pi)) ^ Fintype.card Efree : ℝ) *
            (Real.exp (-(β / 2) * s ^ 2 * bDot ℝ fperp fperp) *
              (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
                Real.exp (2 * Real.pi * β * s * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))))) * gauss0) := fun ρ => by
        have hPtLe : ∀ A : BoxFreeConfig4D L,
            ‖∑' g : Efree → ℤ, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))‖ₑ ≤
            ∑' g : Efree → ℤ, ‖(F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ)) : ℂ)‖ₑ := fun A => by
          by_cases hSG : Summable (fun g : Efree → ℤ => F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ)))
          · rw [← ofReal_norm, Real.norm_of_nonneg (tsum_nonneg fun _ => hEachPos ρ _),
              ENNReal.ofReal_tsum_of_nonneg (fun _ => hEachPos ρ _) hSG]
            exact le_of_eq (tsum_congr fun g => by rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hEachPos ρ _)])
          · rw [tsum_eq_zero_of_not_summable hSG, enorm_zero]; exact bot_le
        have hTile := lintegral_pi_u1_tsum_enorm_eq_volume (fun x : Efree → ℝ => (F_ρ ρ x : ℂ))
          (Complex.continuous_ofReal.comp (hFρ_int ρ).1)
        have hVol : (∫⁻ x : Efree → ℝ, ‖(F_ρ ρ x : ℂ)‖ₑ) = ENNReal.ofReal (∫ x : Efree → ℝ, F_ρ ρ x) := by
          have hEqE : (fun x : Efree → ℝ => ‖(F_ρ ρ x : ℂ)‖ₑ) = fun x => ENNReal.ofReal (F_ρ ρ x) :=
            funext fun x => by rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hEachPos ρ x)]
          rw [hEqE, ← ofReal_integral_eq_lintegral_ofReal (hFρ_int ρ).2.1 (Filter.Eventually.of_forall fun _ => hEachPos ρ _)]
        calc _ ≤ ∫⁻ A : BoxFreeConfig4D L, ∑' g : Efree → ℤ, ‖(F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ)) : ℂ)‖ₑ ∂(μBoxFree4D L) :=
              lintegral_mono hPtLe
          _ = ENNReal.ofReal (1 / (2 * Real.pi)) ^ Fintype.card Efree * ∫⁻ x : Efree → ℝ, ‖(F_ρ ρ x : ℂ)‖ₑ := hTile
          _ = ENNReal.ofReal (((1 / (2 * Real.pi)) ^ Fintype.card Efree : ℝ) *
                (Real.exp (-(β / 2) * s ^ 2 * bDot ℝ fperp fperp) *
                  (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
                    Real.exp (2 * Real.pi * β * s * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))))) * gauss0) := by
              rw [hVol, (hFρ_int ρ).2.2, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
      have hAESM : ∀ ρ : K3, AEStronglyMeasurable (fun A : BoxFreeConfig4D L =>
          ∑' g : Efree → ℤ, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))) (μBoxFree4D L) := fun ρ => by
        obtain ⟨enum, hSurj⟩ := exists_surjective_nat (Efree → ℤ)
        refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
          (f := fun n A => ∑ g ∈ (Finset.range n).image enum, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ)))
          (fun n => (Finset.measurable_sum _ fun g _ => (hFρ_int ρ).1.measurable.comp (measurable_pi_lambda _ fun e =>
            (measurable_pi_apply e |>.comp hLiftMeas).add measurable_const)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun A => ?_)
        have hSumG : Summable (fun g : Efree → ℤ => F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))) := by
          have h := (prod_tsum_eq_tsum_pi_int (fun p n => (Real.exp (-(β / 2) * (bd ℝ L 1 (free1MeasEquiv L (liftA A)).1.ofLp p + s * f p - 2 * Real.pi * (n : ℝ)) ^ 2) : ℂ))
            (fun p => (summable_villainWeight hβ _).congr fun n => by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])).1
          let injG : (Efree → ℤ) → BCochain ℤ L 2 := fun g => poincareH ℤ L 2 ρ.1 + bd ℤ L 1 (fun e => if h : isTreeEdge e then 0 else -g ⟨e, h⟩)
          have hInjG : Function.Injective injG := fun g₁ g₂ hEq => by
            have h1 := (box2DecompEquiv ℤ L).injective (a₁ := (ρ, ⟨fun e => if h : isTreeEdge e then 0 else -g₁ ⟨e, h⟩, fun e he => by simp [he]⟩))
              (a₂ := (ρ, ⟨fun e => if h : isTreeEdge e then 0 else -g₂ ⟨e, h⟩, fun e he => by simp [he]⟩)) hEq
            funext ⟨e, he⟩; have h2 := congrFun (congrArg Subtype.val (Prod.mk.inj h1).2) e; simp [he] at h2; exact h2
          refine (h.comp_injective hInjG).congr fun g => ?_
          dsimp only [Function.comp_apply, F_ρ]
          rw [show (∏ p : BoxCell L 2, ‖(Real.exp (-(β / 2) * (bd ℝ L 1 (free1MeasEquiv L (liftA A)).1.ofLp p + s * f p - 2 * Real.pi * (injG g p : ℝ)) ^ 2) : ℂ)‖) =
              ∏ p : BoxCell L 2, Real.exp (-(β / 2) * (bd ℝ L 1 (free1MeasEquiv L (liftA A)).1.ofLp p + s * f p - 2 * Real.pi * (injG g p : ℝ)) ^ 2) from
              Finset.prod_congr rfl fun p _ => by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le],
            ← Real.exp_sum, hShiftDiff A ρ g]
          congr 1; unfold bDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by
            dsimp only [injG]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        refine hSumG.hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun S => ?_)
        have hIdx : ∀ g ∈ S, ∃ k : ℕ, enum k = g := fun g _ => hSurj g
        choose idx hidx using hIdx
        refine ⟨(S.attach.sup fun g => idx g.1 g.2) + 1, fun n hn g hg => Finset.mem_image.mpr ⟨idx g hg, Finset.mem_range.mpr ?_, hidx g hg⟩⟩
        have hLe := Finset.le_sup (f := fun x : { g // g ∈ S } => idx x.1 x.2) (Finset.mem_attach S ⟨g, hg⟩)
        dsimp only at hLe; omega
      have hSumExp : Summable (fun ρ : K3 => Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
          Real.exp (2 * Real.pi * β * s * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))) :=
        ((summable_monopole_cosh L hβ f s).mul_left 2).of_nonneg_of_le (fun _ => by positivity) fun ρ => by
          rw [Real.cosh_eq]; have := Real.exp_pos (-(2 * Real.pi * β * s * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))))
          have := Real.exp_pos (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))); nlinarith
      have hTop : (∑' ρ : K3, ∫⁻ A : BoxFreeConfig4D L, ‖∑' g : Efree → ℤ, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))‖ₑ ∂(μBoxFree4D L)) ≠ ⊤ := by
        refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hEachInt)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
          (((hSumExp.mul_left _).mul_left _).mul_right gauss0)]
        exact ENNReal.ofReal_ne_top
      exact integral_tsum hAESM hTop
    rw [hSwap]
    have hEachρ : ∀ ρ : K3, (∫ A : BoxFreeConfig4D L, (∑' g : Efree → ℤ, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))) ∂(μBoxFree4D L)) =
        (((1 / (2 * Real.pi)) ^ Fintype.card Efree : ℝ) *
          Real.exp (-(β / 2) * s ^ 2 * bDot ℝ fperp fperp) * gauss0) *
          (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
            Real.exp (2 * Real.pi * β * s * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))) := fun ρ => by
      have hC := integral_pi_u1_tsum_eq_volume (fun x : Efree → ℝ => (F_ρ ρ x : ℂ))
        (Complex.continuous_ofReal.comp (hFρ_int ρ).1) (hFρ_int ρ).2.1.ofReal
      have hRe := congrArg Complex.re hC
      simp_rw [← Complex.ofReal_tsum, ← RCLike.ofReal_eq_complex_ofReal] at hRe
      rw [integral_ofReal, integral_ofReal] at hRe
      simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re, Complex.real_smul,
        ← Complex.ofReal_mul] at hRe
      have hEq : (∫ A : BoxFreeConfig4D L, (∑' g : Efree → ℤ, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))) ∂(μBoxFree4D L)) =
          ((1 / (2 * Real.pi)) ^ Fintype.card Efree : ℝ) * (∫ x : Efree → ℝ, F_ρ ρ x) := hRe
      rw [hEq, (hFρ_int ρ).2.2]; ring
    simp_rw [hEachρ, tsum_mul_left]; ring
  have hNum := hFactor ε
  have hDen := hFactor 0
  rw [boxVillainSourceZ_zero] at hDen
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, Real.exp_zero, one_mul, mul_one] at hDen
  let negK3 : K3 ≃ K3 := ⟨fun ρ => ⟨-ρ.1, by rw [map_neg, ρ.2, neg_zero]⟩, fun ρ => ⟨-ρ.1, by rw [map_neg, ρ.2, neg_zero]⟩,
    fun ρ => Subtype.ext (neg_neg _), fun ρ => Subtype.ext (neg_neg _)⟩
  have hNegInt : ∀ ρ : K3, intToW3 (negK3 ρ) = -(intToW3 ρ) := fun ρ => Subtype.ext (by ext c; simp [intToW3, negK3])
  have hSumExpP : Summable (fun ρ : K3 => Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
      Real.exp (2 * Real.pi * β * ε * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))) :=
    ((summable_monopole_cosh L hβ f ε).mul_left 2).of_nonneg_of_le (fun _ => by positivity) fun ρ => by
      rw [Real.cosh_eq]; have := Real.exp_pos (-(2 * Real.pi * β * ε * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))))
      have := Real.exp_pos (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))); nlinarith
  have hSumExpM : Summable (fun ρ : K3 => Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
      Real.exp (-(2 * Real.pi * β * ε * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))))) :=
    (hSumExpP.comp_injective negK3.injective).congr fun ρ => by
      dsimp only [Function.comp_apply]; rw [hNegInt ρ, map_neg, inner_neg_left, inner_neg_right, neg_neg, inner_neg_left]; ring_nf
  have hSymmCosh : (∑' ρ : K3, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        Real.exp (2 * Real.pi * β * ε * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))) =
      ∑' ρ : K3, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        Real.cosh (2 * Real.pi * β * ε * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))) := by
    have hEqNeg : (∑' ρ : K3, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
          Real.exp (2 * Real.pi * β * ε * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))) =
        ∑' ρ : K3, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
          Real.exp (-(2 * Real.pi * β * ε * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))) := by
      rw [← negK3.tsum_eq]; refine tsum_congr fun ρ => ?_
      rw [hNegInt ρ, map_neg, inner_neg_left, inner_neg_right, neg_neg, inner_neg_left]; ring_nf
    have h2 : 2 * (∑' ρ : K3, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
          Real.exp (2 * Real.pi * β * ε * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f)))) =
        2 * ∑' ρ : K3, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
          Real.cosh (2 * Real.pi * β * ε * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))) := by
      rw [two_mul]; conv_lhs => rhs; rw [hEqNeg]
      rw [← hSumExpP.tsum_add hSumExpM, ← tsum_mul_left]
      exact tsum_congr fun ρ => by rw [Real.cosh_eq]; ring
    linarith
  rw [hNum, hDen, hSymmCosh]
  have hScale : ((1 / (2 * Real.pi)) ^ Fintype.card Efree : ℝ) ≠ 0 := by positivity
  have hMonPos : monopoleZ L β ≠ 0 := (monopoleZ_pos L hβ).ne'
  unfold monopoleZ at hMonPos ⊢
  field_simp [hScale, hGaussPos.ne', hMonPos]; rfl

end RealSourceFactorization

end
end SymmetryPhysics.LatticeGauge.U1NoMassGap
