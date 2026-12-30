/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftHodgeIdentity
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftTorusSobolev
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.U1BoxSpinWaveExactLimit

/-!
# Uniform 4D Discrete Sobolev Bound on `op3Inv` via Half-Integer Reflection Folding

Transfers the 4D periodic-torus Sobolev bound (`U1ThooftTorusSobolev.lean`) to the free-boundary
4D cubical box `Λ_N = [0, N - 1]^4` (`N ≥ 2`) via 16-orthant half-integer reflection folding:

1. `sd_reflectCochain`: exact equivariance of `sd` under half-integer reflections `g : Fin 4 → Bool`.
2. `fold3 N v`: zero-extended 16-orthant fold of `v ∈ W3 (isoL N)` onto `T⁴(2N)`, closed
   (`sd_fold3_eq_zero`), zero-mean, agreeing with `v` on `Λ_N` (`fold3_embBoxCell`), and obeying
   `‖d₂* (fold3 N v)‖₂² = 16 ‖d₂* v‖₂²` (`cochainDot_sdAdj_fold3`).
3. `sq_w3_le_64_mul_bDot_bdAdj`, `abs_op3Inv_bd2_le`, and `abs_op3Inv_bd2_le_norm`:
   for EVERY `N ≥ 2`, `f : BCochain ℝ (isoL N) 2`, and cube `c : BoxCell (isoL N) 3`:
   `|(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c| ≤ 8 * √(boxDualCoulombEnergy (isoL N) f) ≤ 8 * ‖f‖₂`.
-/

open scoped Real BigOperators

namespace SymmetryPhysics.LatticeGauge.U1ThooftDuality

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1NoMassGap
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

noncomputable section

section Fold3Sobolev

/-- Exact equivariance of `sd` under half-integer reflections `g : Fin 4 → Bool`. -/
theorem sd_reflectCochain (N : ℕ) (g : Fin 4 → Bool) {k : ℕ}
    (η : SCochain ℝ (isoL (2 * N)) k) :
    sd ℝ (isoL (2 * N)) k (reflectCochain N g η) = reflectCochain N g (sd ℝ (isoL (2 * N)) k η) := by
  ext ⟨I, x⟩
  simp only [sd, LinearMap.coe_mk, AddHom.coe_mk, reflectCochain, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hFst : (reflectCell N g (I, x)).1 = I := rfl
  simp only [hFst]
  by_cases hμ : μ ∈ I.1
  · rw [dif_pos hμ, dif_pos hμ]
    have hSign : reflectSign g (I.1.erase μ) = (if g μ then -1 else 1) * reflectSign g I.1 := by
      have hIns := reflectSign_insert (g := g) (Finset.notMem_erase μ I.1)
      rw [Finset.insert_erase hμ] at hIns
      by_cases hg : g μ <;> simp [hg] at hIns ⊢ <;> linarith
    have hCellP : reflectCell N g (⟨I.1.erase μ, card_erase_of_mem I.2 hμ⟩, x + stepVec (isoL (2 * N)) μ) =
        if g μ then (⟨I.1.erase μ, card_erase_of_mem I.2 hμ⟩, (reflectCell N g (I, x)).2)
        else (⟨I.1.erase μ, card_erase_of_mem I.2 hμ⟩, (reflectCell N g (I, x)).2 + stepVec (isoL (2 * N)) μ) := by
      by_cases hg : g μ <;> simp only [hg, ↓reduceIte] <;> refine Prod.ext rfl (funext fun ρ => ?_)
      · by_cases hρ : ρ = μ
        · subst hρ; simp [reflectCell, stepVec, hμ, hg]; ring
        · simp [reflectCell, stepVec, hρ]
      · by_cases hρ : ρ = μ
        · subst hρ; simp [reflectCell, stepVec, hg]
        · simp [reflectCell, stepVec, hρ]
    have hCellM : reflectCell N g (⟨I.1.erase μ, card_erase_of_mem I.2 hμ⟩, x) =
        if g μ then (⟨I.1.erase μ, card_erase_of_mem I.2 hμ⟩, (reflectCell N g (I, x)).2 + stepVec (isoL (2 * N)) μ)
        else (⟨I.1.erase μ, card_erase_of_mem I.2 hμ⟩, (reflectCell N g (I, x)).2) := by
      by_cases hg : g μ <;> simp only [hg, ↓reduceIte] <;> refine Prod.ext rfl (funext fun ρ => ?_)
      · by_cases hρ : ρ = μ
        · subst hρ; simp [reflectCell, stepVec, hμ, hg]; ring
        · simp [reflectCell, stepVec, hρ]
      · by_cases hρ : ρ = μ
        · subst hρ; simp [reflectCell, hg]
        · simp [reflectCell, hρ]
    rw [hCellP, hCellM, hSign]
    by_cases hg : g μ <;> simp [hg] <;> ring
  · rw [dif_neg hμ, dif_neg hμ, mul_zero]

/-- Zero-extension of a 3-cochain `v` on `Λ_N` to `T⁴(2N)`. -/
def extZero3 (N : ℕ) [NeZero N] [NeZero (2 * N)] (v : BCochain ℝ (isoL N) 3) :
    SCochain ℝ (isoL (2 * N)) 3 :=
  fun c => if h : ∀ μ : Fin 4, (c.2 μ).val < N ∧ (μ ∈ c.1.1 → (c.2 μ).val + 1 < N) then
    v ⟨(c.1, fun μ => ⟨(c.2 μ).val, (h μ).1⟩), fun μ hμ => (h μ).2 hμ⟩ else 0

/-- 16-orthant reflection fold of a 3-cochain `v` on `Λ_N` to `T⁴(2N)`. -/
def fold3 (N : ℕ) [NeZero N] [NeZero (2 * N)] (v : BCochain ℝ (isoL N) 3) :
    SCochain ℝ (isoL (2 * N)) 3 :=
  fun c => ∑ g : Fin 4 → Bool, reflectCochain N g (extZero3 N v) c

lemma reflectCochain_fold3 (N : ℕ) [NeZero N] [NeZero (2 * N)] (v : BCochain ℝ (isoL N) 3)
    (h : Fin 4 → Bool) : reflectCochain N h (fold3 N v) = fold3 N v := by
  ext c; unfold reflectCochain fold3; rw [Finset.mul_sum]
  let eqv : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
    ⟨fun g μ => xor (h μ) (g μ), fun g μ => xor (h μ) (g μ),
     fun g => funext fun μ => by dsimp only; cases h μ <;> cases g μ <;> rfl,
     fun g => funext fun μ => by dsimp only; cases h μ <;> cases g μ <;> rfl⟩
  refine Fintype.sum_equiv eqv _ _ fun g => ?_
  have hComp := congrFun (reflectCochain_comp N h g (extZero3 N v)) c
  simpa only [reflectCochain, eqv, Equiv.coe_fn_mk] using hComp

lemma reflectCell_embBoxCell_inj (N : ℕ) [NeZero (2 * N)] (hN : 2 ≤ N) {k : ℕ}
    {g₁ g₂ : Fin 4 → Bool} {p₁ p₂ : BoxCell (isoL N) k}
    (hEq : reflectCell N g₁ (embBoxCell N p₁) = reflectCell N g₂ (embBoxCell N p₂)) :
    g₁ = g₂ ∧ p₁ = p₂ := by
  have hDir : p₁.1.1 = p₂.1.1 := by simpa [reflectCell, embBoxCell] using congrArg Prod.fst hEq
  have hValLt : ∀ (p : BoxCell (isoL N) k) (μ : Fin 4) (b : Bool),
      ((reflectCell N (fun _ => b) (embBoxCell N p)).2 μ).val < N ↔ b = false := fun p μ b => by
    cases b
    · simp only [reflectCell, embBoxCell, Bool.false_eq_true, ↓reduceIte, iff_true]
      have hP : (p.1.2 μ).val < N := (p.1.2 μ).isLt
      have h2N : (p.1.2 μ).val < isoL (2 * N) μ := by dsimp [isoL]; omega
      rw [ZMod.val_natCast_of_lt h2N]; exact hP
    · simp only [Bool.true_eq_false, iff_false]
      change ¬((if μ ∈ p.1.1.1 then -((p.1.2 μ).val : ZMod (2 * N)) - 2
          else -((p.1.2 μ).val : ZMod (2 * N)) - 1).val < N)
      rw [not_lt]
      by_cases hμ : μ ∈ p.1.1.1
      · rw [if_pos hμ]; have hValid : (p.1.2 μ).val + 1 < N := p.2 μ hμ
        have hEqZ : -((p.1.2 μ).val : ZMod (2 * N)) - 2 = (((2 * N - 2 - (p.1.2 μ).val : ℕ) : ZMod (2 * N))) := by
          have hNat : (2 * N - 2 - (p.1.2 μ).val) + (p.1.2 μ).val + 2 = 2 * N := by omega
          have hC : (((2 * N - 2 - (p.1.2 μ).val + (p.1.2 μ).val + 2 : ℕ) : ZMod (2 * N))) = 0 := by
            rw [hNat, ZMod.natCast_self]
          push_cast at hC; linear_combination -hC
        rw [hEqZ, ZMod.val_natCast_of_lt (by dsimp [isoL]; omega)]; omega
      · rw [if_neg hμ]; have hLt : (p.1.2 μ).val < N := (p.1.2 μ).isLt
        have hEqZ : -((p.1.2 μ).val : ZMod (2 * N)) - 1 = (((2 * N - 1 - (p.1.2 μ).val : ℕ) : ZMod (2 * N))) := by
          have hNat : (2 * N - 1 - (p.1.2 μ).val) + (p.1.2 μ).val + 1 = 2 * N := by omega
          have hC : (((2 * N - 1 - (p.1.2 μ).val + (p.1.2 μ).val + 1 : ℕ) : ZMod (2 * N))) = 0 := by
            rw [hNat, ZMod.natCast_self]
          push_cast at hC; linear_combination -hC
        rw [hEqZ, ZMod.val_natCast_of_lt (by dsimp [isoL]; omega)]; omega
  have hG : g₁ = g₂ := funext fun μ => by
    have hv := congrFun (congrArg Prod.snd hEq) μ
    have h1 := hValLt p₁ μ (g₁ μ); have h2 := hValLt p₂ μ (g₂ μ)
    have hv' : ((reflectCell N (fun _ => g₁ μ) (embBoxCell N p₁)).2 μ).val =
        ((reflectCell N (fun _ => g₂ μ) (embBoxCell N p₂)).2 μ).val := congrArg ZMod.val hv
    rw [hv'] at h1; cases hg1 : g₁ μ <;> cases hg2 : g₂ μ <;> simp_all
  subst hG
  refine ⟨rfl, boxCell_ext (congrArg Subtype.val hDir) fun μ => ?_⟩
  have hEmb : embBoxCell N p₁ = embBoxCell N p₂ := by
    have := congrArg (reflectCell N g₁) hEq; rwa [reflectCell_invol, reflectCell_invol] at this
  have hv : ((p₁.1.2 μ).val : ZMod (2 * N)) = ((p₂.1.2 μ).val : ZMod (2 * N)) :=
    congrFun (congrArg Prod.snd hEmb) μ
  have h1 : (p₁.1.2 μ).val < 2 * N := by have := (p₁.1.2 μ).isLt; dsimp [isoL] at this; omega
  have h2 : (p₂.1.2 μ).val < 2 * N := by have := (p₂.1.2 μ).isLt; dsimp [isoL] at this; omega
  have hv' := congrArg ZMod.val hv
  rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv'

lemma fold3_embBoxCell (N : ℕ) [NeZero N] [NeZero (2 * N)] (hN : 2 ≤ N)
    (v : BCochain ℝ (isoL N) 3) (c : BoxCell (isoL N) 3) :
    fold3 N v (embBoxCell N c) = v c := by
  unfold fold3
  rw [Finset.sum_eq_single (fun _ => false)]
  · unfold reflectCochain extZero3 reflectSign
    have hF : (c.1.1.1.filter fun _ => false) = ∅ := by simp
    have hRefl : reflectCell N (fun _ => false) (embBoxCell N c) = embBoxCell N c :=
      Prod.ext rfl (funext fun μ => by simp [reflectCell])
    have hCond : ∀ μ : Fin 4, ((embBoxCell N c).2 μ).val < N ∧
        (μ ∈ (embBoxCell N c).1.1 → ((embBoxCell N c).2 μ).val + 1 < N) := fun μ => by
      have hLt : (c.1.2 μ).val < N := (c.1.2 μ).isLt
      have h2N : (c.1.2 μ).val < isoL (2 * N) μ := by dsimp [isoL]; omega
      change (((c.1.2 μ).val : ZMod (2 * N)).val < N) ∧
        (μ ∈ c.1.1.1 → ((c.1.2 μ).val : ZMod (2 * N)).val + 1 < N)
      rw [ZMod.val_natCast_of_lt h2N]
      exact ⟨hLt, fun hμ => c.2 μ hμ⟩
    rw [hRefl, dif_pos hCond]; simp only [embBoxCell, hF, Finset.card_empty, pow_zero, one_mul]
    congr 1; exact boxCell_ext rfl fun μ => by
      have hLt : (c.1.2 μ).val < N := (c.1.2 μ).isLt
      have h2N : (c.1.2 μ).val < isoL (2 * N) μ := by dsimp [isoL]; omega
      exact ZMod.val_natCast_of_lt h2N
  · intro g _ hg
    unfold reflectCochain extZero3; split_ifs with hCond
    · exfalso
      let c' : BoxCell (isoL N) 3 := ⟨((reflectCell N g (embBoxCell N c)).1,
        fun μ => ⟨((reflectCell N g (embBoxCell N c)).2 μ).val, (hCond μ).1⟩), fun μ hμ => (hCond μ).2 hμ⟩
      have hEq : reflectCell N g (embBoxCell N c) = reflectCell N (fun _ => false) (embBoxCell N c') :=
        Prod.ext rfl (funext fun μ => by simp [reflectCell, embBoxCell, c'])
      exact hg (reflectCell_embBoxCell_inj N hN hEq).1
    · rw [mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `fold3 N v` is closed (`d₃ (fold3 N v) = 0`) on `T⁴(2N)` for every `v ∈ W3 (isoL N)`. -/
theorem sd_fold3_eq_zero (N : ℕ) [NeZero N] [NeZero (2 * N)] (hN : 2 ≤ N) (v : W3 (isoL N)) :
    sd ℝ (isoL (2 * N)) 3 (fold3 N v.1.ofLp) = 0 := by
  ext q; rw [Pi.zero_apply]
  have hU : q.1.1 = Finset.univ := Finset.eq_univ_of_card _ (by simp [q.1.2])
  have hReflInv : ∀ g : Fin 4 → Bool,
      reflectCochain N g (sd ℝ (isoL (2 * N)) 3 (fold3 N v.1.ofLp)) =
      sd ℝ (isoL (2 * N)) 3 (fold3 N v.1.ofLp) := fun g => by
    rw [← sd_reflectCochain, reflectCochain_fold3]
  by_cases hCut : ∃ μ : Fin 4, (q.2 μ).val = N - 1 ∨ (q.2 μ).val = 2 * N - 1
  · obtain ⟨μ, hμ⟩ := hCut
    let g : Fin 4 → Bool := fun ρ => decide (ρ = μ)
    have hFix : reflectCell N g q = q := Prod.ext rfl (funext fun ρ => by
      dsimp only [reflectCell, g]
      by_cases hρ : ρ = μ
      · subst hρ; simp only [decide_true, ↓reduceIte, hU, Finset.mem_univ]
        rcases hμ with h1 | h2
        · have hN1 : q.2 ρ = ((N - 1 : ℕ) : ZMod (2 * N)) := by rw [← h1, ZMod.natCast_zmod_val]
          rw [hN1]; have hNat : (N - 1) + (N - 1) + 2 = 2 * N := by omega
          have hC : ((((N - 1) + (N - 1) + 2 : ℕ) : ZMod (2 * N))) = 0 := by rw [hNat, ZMod.natCast_self]
          push_cast at hC; linear_combination -hC
        · have hN2 : q.2 ρ = ((2 * N - 1 : ℕ) : ZMod (2 * N)) := by rw [← h2, ZMod.natCast_zmod_val]
          rw [hN2]; have hNat : (2 * N - 1) + (2 * N - 1) + 2 = 2 * (2 * N) := by omega
          have hC : ((((2 * N - 1) + (2 * N - 1) + 2 : ℕ) : ZMod (2 * N))) = 0 := by
            rw [hNat, Nat.cast_mul, ZMod.natCast_self, mul_zero]
          push_cast at hC; linear_combination -hC
      · simp [hρ])
    have hSign : reflectSign g q.1.1 = -1 := by
      unfold reflectSign; rw [hU]
      have hF : (Finset.univ.filter fun ρ : Fin 4 => g ρ) = {μ} := by ext ρ; simp [g]
      rw [hF, Finset.card_singleton, pow_one]
    have hEq := congrFun (hReflInv g) q
    unfold reflectCochain at hEq; rw [hFix, hSign] at hEq; linarith
  · push Not at hCut
    let g : Fin 4 → Bool := fun μ => decide (N ≤ (q.2 μ).val)
    let q' := reflectCell N g q
    have hInBox : ∀ μ : Fin 4, (q'.2 μ).val + 1 < N := fun μ => by
      have hc := hCut μ; have hLt : (q.2 μ).val < 2 * N := (q.2 μ).val_lt
      dsimp only [q', reflectCell, g]
      by_cases hGe : N ≤ (q.2 μ).val
      · rw [if_pos (decide_eq_true hGe), if_pos (by rw [hU]; exact Finset.mem_univ μ)]
        have hEqZ : -q.2 μ - 2 = (((2 * N - 2 - (q.2 μ).val : ℕ) : ZMod (2 * N))) := by
          have hNat : (2 * N - 2 - (q.2 μ).val) + (q.2 μ).val + 2 = 2 * N := by omega
          have hC : (((2 * N - 2 - (q.2 μ).val + (q.2 μ).val + 2 : ℕ) : ZMod (2 * N))) = 0 := by
            rw [hNat, ZMod.natCast_self]
          push_cast at hC; rw [ZMod.natCast_zmod_val] at hC; linear_combination -hC
        rw [hEqZ, ZMod.val_natCast_of_lt (by dsimp [isoL]; omega)]; omega
      · rw [if_neg (by simp [hGe])]; omega
    let qBox : BoxCell (isoL N) 4 :=
      ⟨(q'.1, fun μ => ⟨(q'.2 μ).val, lt_trans (Nat.lt_succ_self _) (hInBox μ)⟩), fun μ _ => hInBox μ⟩
    have hq'Eq : q' = embBoxCell N qBox :=
      Prod.ext rfl (funext fun μ => by simp [embBoxCell, qBox])
    have hInv := congrFun (hReflInv g) q
    have hSdBox : sd ℝ (isoL (2 * N)) 3 (fold3 N v.1.ofLp) (embBoxCell N qBox) =
        bd ℝ (isoL N) 3 v.1.ofLp qBox := by
      simp only [sd, bd, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have hFst : (embBoxCell N qBox).1 = qBox.1.1 := rfl
      simp only [hFst]
      have hμ : μ ∈ qBox.1.1.1 := by change μ ∈ q.1.1; rw [hU]; exact Finset.mem_univ μ
      rw [dif_pos hμ, dif_pos hμ]
      have hP : embBoxCell N (boxFacePlus qBox μ hμ) =
          (⟨qBox.1.1.1.erase μ, card_erase_of_mem qBox.1.1.2 hμ⟩, (embBoxCell N qBox).2 + stepVec (isoL (2 * N)) μ) :=
        Prod.ext rfl (funext fun ρ => by
          by_cases hρ : ρ = μ
          · subst hρ; simp [embBoxCell, boxFacePlus, boxStep, stepVec]
          · simp [embBoxCell, boxFacePlus, boxStep, stepVec, hρ])
      have hM : embBoxCell N (boxFaceMinus qBox μ hμ) =
          (⟨qBox.1.1.1.erase μ, card_erase_of_mem qBox.1.1.2 hμ⟩, (embBoxCell N qBox).2) := rfl
      rw [← hP, ← hM, fold3_embBoxCell N hN, fold3_embBoxCell N hN]
    unfold reflectCochain at hInv
    rw [show reflectCell N g q = q' from rfl, hq'Eq, hSdBox, v.2, Pi.zero_apply, mul_zero] at hInv
    exact hInv.symm

/-- Exact 16-orthant `L²` norm identity `‖d₂* (fold3 N v)‖₂² = 16 ‖d₂* v‖₂²`. -/
theorem cochainDot_sdAdj_fold3 (N : ℕ) [NeZero N] [NeZero (2 * N)] (hN : 2 ≤ N)
    (v : BCochain ℝ (isoL N) 3) :
    cochainDot ℝ (sdAdj ℝ (isoL (2 * N)) 2 (fold3 N v)) (sdAdj ℝ (isoL (2 * N)) 2 (fold3 N v)) =
      16 * bDot ℝ (bdAdj ℝ (isoL N) 2 v) (bdAdj ℝ (isoL N) 2 v) := by
  let B₀ : SCochain ℝ (isoL (2 * N)) 2 := sdAdj ℝ (isoL (2 * N)) 2 (extZero3 N v)
  have hFoldEq : sdAdj ℝ (isoL (2 * N)) 2 (fold3 N v) =
      fun p => ∑ g : Fin 4 → Bool, reflectCochain N g B₀ p := by
    have hSum : fold3 N v = ∑ g : Fin 4 → Bool, reflectCochain N g (extZero3 N v) := by
      ext c; simp [fold3]
    rw [hSum, map_sum]; ext p; simp only [Finset.sum_apply, sdAdj_reflectCochain]; rfl
  have hSuppB0 : ∀ p : Cell (isoL (2 * N)) 2, B₀ p ≠ 0 → ∃ p' : BoxCell (isoL N) 2, embBoxCell N p' = p := by
    intro p hp; by_contra hNot
    apply hp; unfold B₀; simp only [sdAdj, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases hμ : μ ∉ p.1.1
    · rw [dif_pos hμ]
      have hZero : ∀ (y : Vertex (isoL (2 * N))),
          (y = p.2 - stepVec (isoL (2 * N)) μ ∨ y = p.2) →
          extZero3 N v (⟨insert μ p.1.1, card_insert_of_not_mem p.1.2 hμ⟩, y) = 0 := fun y hy => by
        unfold extZero3; split_ifs with hc
        · exfalso; apply hNot
          have hpIn : ∀ ρ : Fin 4, (p.2 ρ).val < N ∧ (ρ ∈ p.1.1 → (p.2 ρ).val + 1 < N) := fun ρ => by
            rcases hy with rfl | rfl
            · by_cases hρ : ρ = μ
              · subst hρ
                have h1 := (hc ρ).2 (Finset.mem_insert_self ρ p.1.1)
                have hSub : ((p.2 ρ - 1 : ZMod (2 * N)).val) + 1 < N := by simpa [stepVec] using h1
                have hpLt : (p.2 ρ).val < N := by
                  by_cases hz : (p.2 ρ).val = 0
                  · exfalso
                    have hEqZ : (p.2 ρ - 1 : ZMod (2 * N)) = ((2 * N - 1 : ℕ) : ZMod (2 * N)) := by
                      have hp0 : p.2 ρ = 0 := (ZMod.val_eq_zero _).mp hz
                      rw [hp0, zero_sub]; have hC : ((2 * N - 1 + 1 : ℕ) : ZMod (2 * N)) = 0 := by
                        rw [show 2 * N - 1 + 1 = 2 * N by omega, ZMod.natCast_self]
                      push_cast at hC; linear_combination -hC
                    rw [hEqZ, ZMod.val_natCast_of_lt (by dsimp [isoL]; omega)] at hSub; omega
                  · have hEqZ : (p.2 ρ - 1 : ZMod (2 * N)) = (((p.2 ρ).val - 1 : ℕ) : ZMod (2 * N)) := by
                      rw [Nat.cast_sub (Nat.pos_of_ne_zero hz), ZMod.natCast_zmod_val, Nat.cast_one]
                    have hpValLt : (p.2 ρ).val < 2 * N := (p.2 ρ).val_lt
                    rw [hEqZ, ZMod.val_natCast_of_lt (by dsimp [isoL]; omega)] at hSub; omega
                exact ⟨hpLt, fun hIn => absurd hIn hμ⟩
              · have h1 := hc ρ; simp only [Pi.sub_apply, stepVec, Pi.single_eq_of_ne hρ, sub_zero] at h1
                exact ⟨h1.1, fun hIn => h1.2 (Finset.mem_insert_of_mem hIn)⟩
            · exact ⟨(hc ρ).1, fun hIn => (hc ρ).2 (Finset.mem_insert_of_mem hIn)⟩
          exact ⟨⟨(p.1, fun ρ => ⟨(p.2 ρ).val, (hpIn ρ).1⟩), fun ρ hρ => (hpIn ρ).2 hρ⟩,
            Prod.ext rfl (funext fun ρ => by simp [embBoxCell])⟩
        · rfl
      rw [hZero _ (Or.inl rfl), hZero _ (Or.inr rfl), sub_self, mul_zero]
    · rw [dif_neg hμ]
  have hB0Emb : ∀ p : BoxCell (isoL N) 2, B₀ (embBoxCell N p) = bdAdj ℝ (isoL N) 2 v p := fun p => by
    unfold B₀; simp only [sdAdj, bdAdj, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hFst : (embBoxCell N p).1 = p.1.1 := rfl
    simp only [hFst]
    by_cases hμ : μ ∉ p.1.1.1
    · rw [dif_pos hμ, dif_pos hμ]; congr 1; congr 1
      · by_cases hpos : 0 < (p.1.2 μ).val
        · rw [dif_pos hpos]; unfold extZero3
          have hc : ∀ ρ : Fin 4, (((embBoxCell N p).2 - stepVec (isoL (2 * N)) μ) ρ).val < N ∧
              (ρ ∈ insert μ p.1.1.1 → (((embBoxCell N p).2 - stepVec (isoL (2 * N)) μ) ρ).val + 1 < N) := fun ρ => by
            by_cases hρ : ρ = μ
            · subst hρ; simp only [embBoxCell, Pi.sub_apply, stepVec, Pi.single_eq_same]
              have hLt : (p.1.2 ρ).val < N := (p.1.2 ρ).isLt
              have hSubVal : (((p.1.2 ρ).val : ZMod (2 * N)) - 1).val = (p.1.2 ρ).val - 1 := by
                rw [show ((p.1.2 ρ).val : ZMod (2 * N)) - 1 = (((p.1.2 ρ).val - 1 : ℕ) : ZMod (2 * N)) by
                  rw [Nat.cast_sub hpos, Nat.cast_one]]
                exact ZMod.val_natCast_of_lt (by dsimp [isoL]; omega)
              rw [hSubVal]; exact ⟨by omega, fun _ => by omega⟩
            · simp only [embBoxCell, Pi.sub_apply, stepVec, Pi.single_eq_of_ne hρ, sub_zero]
              have hLt : (p.1.2 ρ).val < N := (p.1.2 ρ).isLt
              have h2N : (p.1.2 ρ).val < isoL (2 * N) ρ := by dsimp [isoL]; omega
              rw [ZMod.val_natCast_of_lt h2N]
              exact ⟨hLt, fun hIn => p.2 ρ ((Finset.mem_insert.mp hIn).resolve_left hρ)⟩
          rw [dif_pos hc]; congr 1; refine boxCell_ext rfl fun ρ => ?_
          by_cases hρ : ρ = μ
          · subst hρ; simp only [embBoxCell, boxCofaceBack, boxStepBack_self, Pi.sub_apply, stepVec, Pi.single_eq_same]
            have hLt : (p.1.2 ρ).val < N := (p.1.2 ρ).isLt
            rw [show ((p.1.2 ρ).val : ZMod (2 * N)) - 1 = (((p.1.2 ρ).val - 1 : ℕ) : ZMod (2 * N)) by
              rw [Nat.cast_sub hpos, Nat.cast_one]]
            exact ZMod.val_natCast_of_lt (by dsimp [isoL]; omega)
          · simp only [embBoxCell, boxCofaceBack, boxStepBack_ne _ _ hρ, Pi.sub_apply, stepVec, Pi.single_eq_of_ne hρ, sub_zero]
            have hLt : (p.1.2 ρ).val < N := (p.1.2 ρ).isLt
            exact ZMod.val_natCast_of_lt (by dsimp [isoL]; omega)
        · rw [dif_neg hpos]; unfold extZero3; split_ifs with hc
          · exfalso
            have h1 := (hc μ).1
            simp only [embBoxCell, Pi.sub_apply, stepVec, Pi.single_eq_same,
              show (p.1.2 μ).val = 0 by omega, Nat.cast_zero, zero_sub] at h1
            have hEqZ : (-1 : ZMod (2 * N)) = ((2 * N - 1 : ℕ) : ZMod (2 * N)) := by
              have hC : ((2 * N - 1 + 1 : ℕ) : ZMod (2 * N)) = 0 := by
                rw [show 2 * N - 1 + 1 = 2 * N by omega, ZMod.natCast_self]
              push_cast at hC; linear_combination -hC
            rw [hEqZ, ZMod.val_natCast_of_lt (by dsimp [isoL]; omega)] at h1; omega
          · rfl
      · by_cases hlt : (p.1.2 μ).val + 1 < N
        · rw [dif_pos hlt]; unfold extZero3
          have hc : ∀ ρ : Fin 4, ((embBoxCell N p).2 ρ).val < N ∧
              (ρ ∈ insert μ p.1.1.1 → ((embBoxCell N p).2 ρ).val + 1 < N) := fun ρ => by
            have hLt : (p.1.2 ρ).val < N := (p.1.2 ρ).isLt
            have h2N : (p.1.2 ρ).val < isoL (2 * N) ρ := by dsimp [isoL]; omega
            change ((p.1.2 ρ).val : ZMod (2 * N)).val < N ∧
              (ρ ∈ insert μ p.1.1.1 → ((p.1.2 ρ).val : ZMod (2 * N)).val + 1 < N)
            rw [ZMod.val_natCast_of_lt h2N]
            refine ⟨hLt, fun hIn => ?_⟩
            rcases Finset.mem_insert.mp hIn with rfl | hIn'
            · exact hlt
            · exact p.2 ρ hIn'
          rw [dif_pos hc]; congr 1; refine boxCell_ext rfl fun ρ => by
            simp only [embBoxCell, boxCofaceFwd]
            have hLt : (p.1.2 ρ).val < N := (p.1.2 ρ).isLt
            exact ZMod.val_natCast_of_lt (by dsimp [isoL]; omega)
        · rw [dif_neg hlt]; unfold extZero3; split_ifs with hc
          · exfalso; have h1 := (hc μ).2 (Finset.mem_insert_self μ _)
            have hLt : (p.1.2 μ).val < N := (p.1.2 μ).isLt
            have h2N : (p.1.2 μ).val < isoL (2 * N) μ := by dsimp [isoL]; omega
            change ((p.1.2 μ).val : ZMod (2 * N)).val + 1 < N at h1
            rw [ZMod.val_natCast_of_lt h2N] at h1; omega
          · rfl
    · rw [dif_neg hμ, dif_neg hμ]
  have hOrth : ∀ g h : Fin 4 → Bool, g ≠ h →
      cochainDot ℝ (reflectCochain N g B₀) (reflectCochain N h B₀) = 0 := fun g h hne => by
    unfold cochainDot; refine Finset.sum_eq_zero fun p _ => ?_
    by_cases h1 : reflectCochain N g B₀ p = 0
    · rw [h1, zero_mul]
    · by_cases h2 : reflectCochain N h B₀ p = 0
      · rw [h2, mul_zero]
      · exfalso
        have hB1 : B₀ (reflectCell N g p) ≠ 0 := fun h0 => h1 (by simp [reflectCochain, h0])
        have hB2 : B₀ (reflectCell N h p) ≠ 0 := fun h0 => h2 (by simp [reflectCochain, h0])
        obtain ⟨p₁, hp₁⟩ := hSuppB0 _ hB1; obtain ⟨p₂, hp₂⟩ := hSuppB0 _ hB2
        have hEq : reflectCell N g (embBoxCell N p₁) = reflectCell N h (embBoxCell N p₂) := by
          rw [hp₁, hp₂, reflectCell_invol, reflectCell_invol]
        exact hne (reflectCell_embBoxCell_inj N hN hEq).1
  have hB0Norm : cochainDot ℝ B₀ B₀ = bDot ℝ (bdAdj ℝ (isoL N) 2 v) (bdAdj ℝ (isoL N) 2 v) := by
    unfold cochainDot bDot
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (embBoxCell N)))]
    · rw [Finset.sum_image fun p₁ _ p₂ _ h =>
        (reflectCell_embBoxCell_inj N hN (by
          show reflectCell N (fun _ => false) (embBoxCell N p₁) = reflectCell N (fun _ => false) (embBoxCell N p₂)
          simpa [reflectCell] using h)).2]
      exact Finset.sum_congr rfl fun p _ => by rw [hB0Emb p]
    · intro p _ hpNot
      have h0 : B₀ p = 0 := by
        by_contra hne; obtain ⟨p', hp'⟩ := hSuppB0 p hne
        exact hpNot (Finset.mem_image.mpr ⟨p', Finset.mem_univ _, hp'⟩)
      simp [h0]
  rw [hFoldEq]
  have hExpand : cochainDot ℝ (fun p => ∑ g : Fin 4 → Bool, reflectCochain N g B₀ p)
        (fun p => ∑ g : Fin 4 → Bool, reflectCochain N g B₀ p) =
      ∑ g : Fin 4 → Bool, ∑ h : Fin 4 → Bool,
        cochainDot ℝ (reflectCochain N g B₀) (reflectCochain N h B₀) := by
    unfold cochainDot; simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hExpand]
  have hDiag : ∀ g : Fin 4 → Bool,
      (∑ h : Fin 4 → Bool, cochainDot ℝ (reflectCochain N g B₀) (reflectCochain N h B₀)) = cochainDot ℝ B₀ B₀ := fun g => by
    rw [Finset.sum_eq_single g (fun h _ hne => hOrth g h hne.symm) (fun h => absurd (Finset.mem_univ g) h),
      cochainDot_reflectCochain_bilin]
  simp_rw [hDiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hB0Norm]
  rw [show (Fintype.card (Fin 4 → Bool) : ℝ) = 16 by norm_cast]

/-- **Uniform 4D Discrete Sobolev Bound on `W3 (isoL N)` (`N ≥ 2`):**
For EVERY `N ≥ 2`, `v ∈ W3 (isoL N)`, and cube `c : BoxCell (isoL N) 3`:
`(v c)² ≤ 64 * ‖d₂* v‖₂²`. -/
theorem sq_w3_le_64_mul_bDot_bdAdj {N : ℕ} [NeZero N] (hN : 2 ≤ N) (v : W3 (isoL N))
    (c : BoxCell (isoL N) 3) :
    (v.1.ofLp c) ^ 2 ≤ 64 * bDot ℝ (bdAdj ℝ (isoL N) 2 v.1.ofLp) (bdAdj ℝ (isoL N) 2 v.1.ofLp) := by
  have : NeZero (2 * N) := ⟨by omega⟩
  let ω := fold3 N v.1.ofLp
  let A := dual1Of3 ω
  have hZero : ∀ μ : Fin 4, ∑ x : Vertex (isoL (2 * N)), A (edgeCell (isoL (2 * N)) μ x) = 0 := fun μ => by
    obtain ⟨ν, hν⟩ : ∃ ν : Fin 4, ν ∈ (dir3Compl μ).1 :=
      Finset.card_pos.mp (by rw [(dir3Compl μ).2]; decide)
    let g : Fin 4 → Bool := fun ρ => decide (ρ = ν)
    have hSign : reflectSign g (dir3Compl μ).1 = -1 := by
      unfold reflectSign
      have hF : (dir3Compl μ).1.filter (fun ρ => g ρ) = {ν} := by
        ext ρ; simp only [Finset.mem_filter, Finset.mem_singleton, g, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hν, h⟩⟩
      rw [hF, Finset.card_singleton, pow_one]
    let eqvX : Vertex (isoL (2 * N)) ≃ Vertex (isoL (2 * N)) :=
      { toFun := fun x => (reflectCell N g (dir3Compl μ, x)).2
        invFun := fun x => (reflectCell N g (dir3Compl μ, x)).2
        left_inv := fun x => congrArg Prod.snd (reflectCell_invol N g (dir3Compl μ, x))
        right_inv := fun x => congrArg Prod.snd (reflectCell_invol N g (dir3Compl μ, x)) }
    have hNeg : (∑ x : Vertex (isoL (2 * N)), A (edgeCell (isoL (2 * N)) μ x)) =
        -(∑ x : Vertex (isoL (2 * N)), A (edgeCell (isoL (2 * N)) μ x)) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv eqvX _ _ fun x => ?_
      simp only [A, dual1Of3_edgeCell]
      have hInv := congrFun (reflectCochain_fold3 N v.1.ofLp g) (dir3Compl μ, x)
      unfold reflectCochain at hInv; rw [hSign] at hInv
      change ω (dir3Compl μ, x) = -ω (reflectCell N g (dir3Compl μ, x))
      linarith
    linarith
  let μ := dir3ComplEquiv.symm c.1.1
  have hDir : dir3Compl μ = c.1.1 := dir3ComplEquiv.apply_symm_apply c.1.1
  have hVal : v.1.ofLp c = A (edgeCell (isoL (2 * N)) μ (embBoxCell N c).2) := by
    dsimp only [A]; rw [← fold3_embBoxCell N hN v.1.ofLp c, dual1Of3_edgeCell]
    exact congrArg ω (Prod.ext hDir.symm rfl)
  have hSob := torus_sobolev1_sq_le (2 * N) (by omega) A hZero μ (embBoxCell N c).2
  rw [← hVal, cochainDot_dual1Of3_hodgeLap1_eq, sd_fold3_eq_zero N hN v,
    show cochainDot ℝ (0 : SCochain ℝ (isoL (2 * N)) 4) 0 = 0 by unfold cochainDot; simp,
    add_zero, cochainDot_sdAdj_fold3 N hN v.1.ofLp] at hSob
  linarith

/-- **Uniform `L^∞` Sobolev Bound on `op3Inv (isoL N) (bd2ToW3 (isoL N) f)` (`N ≥ 2`):**
`|(G₃ d₂ f)_c| ≤ 8 * √(E_dual(d₂ f))` for EVERY `N ≥ 2`, `f`, and cube `c`. -/
theorem abs_op3Inv_bd2_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) (f : BCochain ℝ (isoL N) 2)
    (c : BoxCell (isoL N) 3) :
    |(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c| ≤
      8 * Real.sqrt (boxDualCoulombEnergy (isoL N) f) := by
  have hSq := sq_w3_le_64_mul_bDot_bdAdj hN (op3Inv (isoL N) (bd2ToW3 (isoL N) f)) c
  have hEq : bDot ℝ (bdAdj ℝ (isoL N) 2 (op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp)
      (bdAdj ℝ (isoL N) 2 (op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp) =
      boxDualCoulombEnergy (isoL N) f :=
    (boxDualCoulombEnergy_eq_bDot_transverse (isoL N) f).symm
  rw [hEq] at hSq
  have hSq' : |(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c| ^ 2 ≤
      (8 * Real.sqrt (boxDualCoulombEnergy (isoL N) f)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (boxDualCoulombEnergy_nonneg _ _)]; linarith
  exact le_of_sq_le_sq hSq' (by positivity)

/-- Box-size-uniform `L^∞` bound in terms of `‖f‖₂`: `|(G₃ d₂ f)_c| ≤ 8 * √(bDot ℝ f f)`. -/
theorem abs_op3Inv_bd2_le_norm {N : ℕ} [NeZero N] (hN : 2 ≤ N) (f : BCochain ℝ (isoL N) 2)
    (c : BoxCell (isoL N) 3) :
    |(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c| ≤ 8 * Real.sqrt (bDot ℝ f f) :=
  (abs_op3Inv_bd2_le hN f c).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (boxDualCoulombEnergy_le_bDot (isoL N) f)) (by norm_num))

end Fold3Sobolev

end
end SymmetryPhysics.LatticeGauge.U1ThooftDuality
