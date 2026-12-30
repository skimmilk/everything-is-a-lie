/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.CompactLie.Classical.SpinGroupClifford
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.PSONTorus.SOBlockCartan

/-!
# Explicit Clifford `Spin(M)` Lifts of Orthogonal Block Rotations & Faithful Center Phases

This module lifts the block-diagonal `SO(M)` rotation matrices `soBlockRot hM θ` explicitly into
the Clifford spin group `CompactSpin M` via `spinGivens` from `SpinGroupClifford.lean`:

1. **Block-Diagonal `Spin(M)` Rotations (`spinBlockRot`):** Defines
   `spinBlockRot hM θ = ∏_{a : Fin m} spinGivens (2a, 2a + 1) (θ a) ∈ CompactSpin M`, proves
   the additive group law `spinBlockRot hM (θ + φ) = spinBlockRot hM θ * spinBlockRot hM φ` and
   exact double-cover projection `(spinCoverHom M (spinBlockRot hM θ)).1.1 = soBlockRot hM θ`.
2. **Faithful `Z(Spin(M))` Center Evaluations Reading Off All Center Fluxes:**
   - **Integer `2π k_a` loops (`SO(3)`, `SO(2k + 1)`, untwisted `Spin(M)`):**
     `spinBlockRot hM (2π k) = (spinNegOne M) ^ (∑ k_a)`, reading off `w₂ = ∑ k_a (mod 2)` directly
     in `Z(Spin(M))` even though its `SO(M)` projection is `I_M`.
   - **Uniform half-integer `π n` (`PSO(4k + 2)`):**
     `spinBlockRot (le_refl (2 * m)) (fun _ => π * n) = (volElem m) ^ n`, reading off the full
     `ℤ₄` flux `n mod 4` in `Z(Spin(4k + 2)) ≃* ℤ₄`.
   - **Chiral-split `(π(n_s - n_c), π(n_s + n_c), …, π(n_s + n_c))` (`PSO(4k)`):**
     `spinBlockRot` equals `(spinNegOne (4k)) ^ n_c * (volElem (2k)) ^ (n_s + n_c) ∈ Z(Spin(4k))`,
     whose image under `centerEquivKlein4` is `((n_c : ZMod 2), (n_s + n_c : ZMod 2))`, faithfully
     reading off BOTH independent `ℤ₂` fluxes `(B_s, B_c)`.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton

open Matrix Real SymmetryPhysics.CompactLie.Spin
open scoped Matrix BigOperators Real

noncomputable section

/-! ### 1. Single-Block Givens Lift in `CompactSpin M` -/

private lemma block_idx_ne {m M : ℕ} (hM : 2 * m ≤ M) (a : Fin m) :
    (⟨2 * a.1, by omega⟩ : Fin M) ≠ ⟨2 * a.1 + 1, by omega⟩ := fun h => by
  have := congrArg Fin.val h; dsimp at this; omega

/-- Single `(2a, 2a + 1)`-plane Givens lift in `CompactSpin M`:
`cos(θ / 2) + sin(θ / 2) ι(e_{2a}) ι(e_{2a+1})`. -/
def spinBlockGivens {m M : ℕ} (hM : 2 * m ≤ M) (a : Fin m) (θ : ℝ) : CompactSpin M :=
  spinGivens (block_idx_ne hM a) θ

lemma spinBlockGivens_val {m M : ℕ} (hM : 2 * m ≤ M) (a : Fin m) (θ : ℝ) :
    (spinBlockGivens hM a θ).1.val =
      Real.cos (θ / 2) • (1 : Cl M) +
        Real.sin (θ / 2) •
          (clι M (basisVec ⟨2 * a.1, by omega⟩) * clι M (basisVec ⟨2 * a.1 + 1, by omega⟩)) :=
  spinGivens_val (block_idx_ne hM a) θ

private lemma block_bivector_sq {m M : ℕ} (hM : 2 * m ≤ M) (a : Fin m) :
    let e0 : Fin M := ⟨2 * a.1, by omega⟩
    let e1 : Fin M := ⟨2 * a.1 + 1, by omega⟩
    (clι M (basisVec e0) * clι M (basisVec e1)) * (clι M (basisVec e0) * clι M (basisVec e1)) = -1 := by
  intro e0 e1
  have hne : e0 ≠ e1 := block_idx_ne hM a
  calc (clι M (basisVec e0) * clι M (basisVec e1)) * (clι M (basisVec e0) * clι M (basisVec e1))
      = clι M (basisVec e0) * (clι M (basisVec e1) * clι M (basisVec e0)) * clι M (basisVec e1) := by
          simp only [mul_assoc]
    _ = -((clι M (basisVec e0) * clι M (basisVec e0)) * (clι M (basisVec e1) * clι M (basisVec e1))) := by
          rw [ι_basisVec_anticomm hne.symm, mul_neg, neg_mul]; simp only [mul_assoc]
    _ = -1 := by rw [ι_mul_ι_unit (dot_basisVec_self e0), ι_mul_ι_unit (dot_basisVec_self e1)]; norm_num

private lemma block_bivector_comm {m M : ℕ} (hM : 2 * m ≤ M) {a b : Fin m} (hab : a ≠ b) :
    let a0 : Fin M := ⟨2 * a.1, by omega⟩
    let a1 : Fin M := ⟨2 * a.1 + 1, by omega⟩
    let b0 : Fin M := ⟨2 * b.1, by omega⟩
    let b1 : Fin M := ⟨2 * b.1 + 1, by omega⟩
    (clι M (basisVec a0) * clι M (basisVec a1)) * (clι M (basisVec b0) * clι M (basisVec b1)) =
      (clι M (basisVec b0) * clι M (basisVec b1)) * (clι M (basisVec a0) * clι M (basisVec a1)) := by
  intro a0 a1 b0 b1
  have hab' : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  have h00 : a0 ≠ b0 := fun h => hab' (by have := congrArg Fin.val h; dsimp [a0, b0] at this; omega)
  have h01 : a0 ≠ b1 := fun h => by have := congrArg Fin.val h; dsimp [a0, b1] at this; omega
  have h10 : a1 ≠ b0 := fun h => by have := congrArg Fin.val h; dsimp [a1, b0] at this; omega
  have h11 : a1 ≠ b1 := fun h => hab' (by have := congrArg Fin.val h; dsimp [a1, b1] at this; omega)
  calc (clι M (basisVec a0) * clι M (basisVec a1)) * (clι M (basisVec b0) * clι M (basisVec b1))
      = clι M (basisVec a0) * (clι M (basisVec a1) * clι M (basisVec b0)) * clι M (basisVec b1) := by
          simp only [mul_assoc]
    _ = -(clι M (basisVec a0) * clι M (basisVec b0) * clι M (basisVec a1) * clι M (basisVec b1)) := by
          rw [ι_basisVec_anticomm h10, mul_neg, neg_mul]; simp only [mul_assoc]
    _ = clι M (basisVec b0) * clι M (basisVec a0) * clι M (basisVec a1) * clι M (basisVec b1) := by
          rw [ι_basisVec_anticomm h00, neg_mul, neg_mul, neg_neg]
    _ = clι M (basisVec b0) * clι M (basisVec a0) * (clι M (basisVec a1) * clι M (basisVec b1)) := by
          simp only [mul_assoc]
    _ = -(clι M (basisVec b0) * (clι M (basisVec a0) * clι M (basisVec b1)) * clι M (basisVec a1)) := by
          rw [ι_basisVec_anticomm h11, mul_neg]; simp only [mul_assoc]
    _ = (clι M (basisVec b0) * clι M (basisVec b1)) * (clι M (basisVec a0) * clι M (basisVec a1)) := by
          rw [ι_basisVec_anticomm h01, mul_neg, neg_mul, neg_neg]; simp only [mul_assoc]

theorem spinBlockGivens_zero {m M : ℕ} (hM : 2 * m ≤ M) (a : Fin m) :
    spinBlockGivens hM a 0 = 1 := by
  apply Subtype.ext; apply Units.ext
  rw [spinBlockGivens_val]; simp

theorem spinBlockGivens_add {m M : ℕ} (hM : 2 * m ≤ M) (a : Fin m) (θ φ : ℝ) :
    spinBlockGivens hM a (θ + φ) = spinBlockGivens hM a θ * spinBlockGivens hM a φ := by
  apply Subtype.ext; apply Units.ext
  change (spinBlockGivens hM a (θ + φ)).1.val =
    (spinBlockGivens hM a θ).1.val * (spinBlockGivens hM a φ).1.val
  rw [spinBlockGivens_val, spinBlockGivens_val, spinBlockGivens_val]
  set B : Cl M := clι M (basisVec ⟨2 * a.1, by omega⟩) * clι M (basisVec ⟨2 * a.1 + 1, by omega⟩)
  have hB2 : B * B = -1 := block_bivector_sq hM a
  have harg : (θ + φ) / 2 = θ / 2 + φ / 2 := by ring
  rw [harg, Real.cos_add, Real.sin_add]
  simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
    mul_one, hB2, smul_neg, sub_smul, add_smul]
  have hc1 : Real.cos (φ / 2) * Real.cos (θ / 2) = Real.cos (θ / 2) * Real.cos (φ / 2) := mul_comm _ _
  have hc2 : Real.cos (φ / 2) * Real.sin (θ / 2) = Real.sin (θ / 2) * Real.cos (φ / 2) := mul_comm _ _
  have hc3 : Real.sin (φ / 2) * Real.cos (θ / 2) = Real.cos (θ / 2) * Real.sin (φ / 2) := mul_comm _ _
  have hc4 : Real.sin (φ / 2) * Real.sin (θ / 2) = Real.sin (θ / 2) * Real.sin (φ / 2) := mul_comm _ _
  rw [hc1, hc2, hc3, hc4]; abel

theorem spinBlockGivens_commute {m M : ℕ} (hM : 2 * m ≤ M) (a b : Fin m) (θ φ : ℝ) :
    spinBlockGivens hM a θ * spinBlockGivens hM b φ =
      spinBlockGivens hM b φ * spinBlockGivens hM a θ := by
  by_cases hab : a = b
  · subst hab; rw [← spinBlockGivens_add, ← spinBlockGivens_add, add_comm]
  · apply Subtype.ext; apply Units.ext
    change (spinBlockGivens hM a θ).1.val * (spinBlockGivens hM b φ).1.val =
      (spinBlockGivens hM b φ).1.val * (spinBlockGivens hM a θ).1.val
    rw [spinBlockGivens_val, spinBlockGivens_val]
    set Ba : Cl M := clι M (basisVec ⟨2 * a.1, by omega⟩) * clι M (basisVec ⟨2 * a.1 + 1, by omega⟩)
    set Bb : Cl M := clι M (basisVec ⟨2 * b.1, by omega⟩) * clι M (basisVec ⟨2 * b.1 + 1, by omega⟩)
    have hcomm : Ba * Bb = Bb * Ba := block_bivector_comm hM hab
    simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
      mul_one, hcomm]
    have h1 : Real.cos (θ / 2) * Real.cos (φ / 2) = Real.cos (φ / 2) * Real.cos (θ / 2) := mul_comm _ _
    have h2 : Real.cos (θ / 2) * Real.sin (φ / 2) = Real.sin (φ / 2) * Real.cos (θ / 2) := mul_comm _ _
    have h3 : Real.sin (θ / 2) * Real.cos (φ / 2) = Real.cos (φ / 2) * Real.sin (θ / 2) := mul_comm _ _
    have h4 : Real.sin (θ / 2) * Real.sin (φ / 2) = Real.sin (φ / 2) * Real.sin (θ / 2) := mul_comm _ _
    rw [h1, h2, h3, h4]; abel

theorem spinBlockGivens_zsmul {m M : ℕ} (hM : 2 * m ≤ M) (a : Fin m) (k : ℤ) (θ : ℝ) :
    spinBlockGivens hM a ((k : ℝ) * θ) = (spinBlockGivens hM a θ) ^ k := by
  induction k using Int.induction_on with
  | zero => simp [spinBlockGivens_zero]
  | succ n ih =>
    push_cast at ih ⊢
    rw [add_mul, one_mul, spinBlockGivens_add, ih, _root_.zpow_add_one]
  | pred n ih =>
    have hmul : spinBlockGivens hM a ((-(n : ℝ) - 1) * θ) * spinBlockGivens hM a θ =
        spinBlockGivens hM a ((-(n : ℝ)) * θ) := by
      rw [← spinBlockGivens_add]; congr 1; ring
    have hmul' : spinBlockGivens hM a ((-(n : ℝ) - 1) * θ) =
        spinBlockGivens hM a ((-(n : ℝ)) * θ) * (spinBlockGivens hM a θ)⁻¹ :=
      eq_mul_inv_of_mul_eq hmul
    push_cast at ih ⊢
    rw [hmul', ih, _root_.zpow_sub_one]

theorem spinBlockGivens_two_pi {m M : ℕ} (hM : 2 * m ≤ M) (h2 : 2 ≤ M) (a : Fin m) :
    spinBlockGivens hM a (2 * π) = spinNegOne M h2 := by
  apply Subtype.ext; apply Units.ext
  rw [spinBlockGivens_val]
  have hpi : 2 * π / 2 = π := by ring
  rw [hpi, Real.cos_pi, Real.sin_pi]
  simp [spinNegOne]

theorem spinBlockGivens_two_pi_int {m M : ℕ} (hM : 2 * m ≤ M) (h2 : 2 ≤ M) (a : Fin m) (k : ℤ) :
    spinBlockGivens hM a (2 * π * (k : ℝ)) = (spinNegOne M h2) ^ k := by
  rw [mul_comm, spinBlockGivens_zsmul, spinBlockGivens_two_pi hM h2 a]

theorem spinBlockGivens_pi_basisPair {m : ℕ} (a : Fin m) :
    spinBlockGivens (le_refl (2 * m)) a π = basisPair m a := by
  apply Subtype.ext; apply Units.ext
  rw [spinBlockGivens_val, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [basisPair, spinPair, spinPairUnit]

theorem spinBlockGivens_pi_int {m : ℕ} (a : Fin m) (k : ℤ) :
    spinBlockGivens (le_refl (2 * m)) a (π * (k : ℝ)) = (basisPair m a) ^ k := by
  have h : π * (k : ℝ) = (k : ℝ) * π := mul_comm _ _
  rw [h, spinBlockGivens_zsmul, spinBlockGivens_pi_basisPair]

/-! ### 2. Full Block-Diagonal `Spin(M)` Rotation & Double-Cover Projection -/

/-- Explicit Clifford `CompactSpin M` lift of `soBlockRot hM θ`:
`∏_{a : Fin m} spinBlockGivens hM a (θ a) ∈ CompactSpin M`. -/
def spinBlockRot {m M : ℕ} (hM : 2 * m ≤ M) (θ : Fin m → ℝ) : CompactSpin M :=
  ((List.finRange m).map (fun a => spinBlockGivens hM a (θ a))).prod

private lemma list_prod_mul_comm {G : Type*} [Group G] {ι : Type*} (f g : ι → G)
    (hcomm : ∀ a b, f a * g b = g b * f a) :
    ∀ L : List ι, (L.map (fun a => f a * g a)).prod = (L.map f).prod * (L.map g).prod
  | [] => by simp
  | a :: t => by
    simp only [List.map_cons, List.prod_cons, list_prod_mul_comm f g hcomm t]
    have hcomm_list : ∀ M : List ι, g a * (M.map f).prod = (M.map f).prod * g a := by
      intro M; induction M with
      | nil => simp
      | cons b s ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [← mul_assoc, ← hcomm b a, mul_assoc, ih, ← mul_assoc]
    rw [mul_assoc (f a), ← mul_assoc (g a), hcomm_list t, mul_assoc, ← mul_assoc]

theorem spinBlockRot_zero {m M : ℕ} (hM : 2 * m ≤ M) :
    spinBlockRot hM 0 = 1 := by
  unfold spinBlockRot
  have h1 : ∀ L : List (Fin m), (L.map (fun a => spinBlockGivens hM a (0 : ℝ))).prod = 1 := by
    intro L; induction L with
    | nil => simp
    | cons a t ih => simp [spinBlockGivens_zero]
  exact h1 (List.finRange m)

theorem spinBlockRot_add {m M : ℕ} (hM : 2 * m ≤ M) (θ φ : Fin m → ℝ) :
    spinBlockRot hM (θ + φ) = spinBlockRot hM θ * spinBlockRot hM φ := by
  unfold spinBlockRot
  have hfn : (fun a : Fin m => spinBlockGivens hM a ((θ + φ) a)) =
      fun a => spinBlockGivens hM a (θ a) * spinBlockGivens hM a (φ a) := by
    funext a; exact spinBlockGivens_add hM a (θ a) (φ a)
  rw [hfn]
  exact list_prod_mul_comm (fun a => spinBlockGivens hM a (θ a))
    (fun a => spinBlockGivens hM a (φ a))
    (fun a b => spinBlockGivens_commute hM a b (θ a) (φ b)) (List.finRange m)

theorem spinBlockRot_commute {m M : ℕ} (hM : 2 * m ≤ M) (θ φ : Fin m → ℝ) :
    spinBlockRot hM θ * spinBlockRot hM φ = spinBlockRot hM φ * spinBlockRot hM θ := by
  rw [← spinBlockRot_add, ← spinBlockRot_add, add_comm]

theorem spinBlockRot_mul_neg {m M : ℕ} (hM : 2 * m ≤ M) (θ : Fin m → ℝ) :
    spinBlockRot hM θ * spinBlockRot hM (-θ) = 1 := by
  rw [← spinBlockRot_add, add_neg_cancel, spinBlockRot_zero]

private lemma spinCoverHom_spinBlockGivens_eq {m M : ℕ} (hM : 2 * m ≤ M) (a : Fin m) (θ : ℝ) :
    (spinCoverHom M (spinBlockGivens hM a θ)).1.1 =
      soBlockRot hM (fun b => if b = a then θ else 0) := by
  let e0 : Fin M := ⟨2 * a.1, by omega⟩
  let e1 : Fin M := ⟨2 * a.1 + 1, by omega⟩
  have hne : e0 ≠ e1 := block_idx_ne hM a
  have hcov := spinCoverHom_spinGivens_basisVec hne θ
  have hfix : ∀ k : Fin M, k ≠ e0 → k ≠ e1 →
      (spinCoverHom M (spinBlockGivens hM a θ)).1.1 *ᵥ basisVec k = basisVec k := by
    intro k hk0 hk1
    unfold spinBlockGivens spinGivens
    rw [spinCoverHom_spinPair]
    change (reflectMat (basisVec e0) * reflectMat ((-Real.cos (θ / 2)) • basisVec e0 +
      Real.sin (θ / 2) • basisVec e1)) *ᵥ basisVec k = basisVec k
    rw [← Matrix.mulVec_mulVec, reflectMat_mulVec, reflectMat_mulVec]
    unfold reflect
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul,
      dot_basisVec_ne hk0.symm, dot_basisVec_ne hk1.symm]
    simp [dot_basisVec_ne hk0.symm]
  ext i j
  have hcol : ∀ v : E M, (spinCoverHom M (spinBlockGivens hM a θ)).1.1 i j =
      ((spinCoverHom M (spinBlockGivens hM a θ)).1.1 *ᵥ basisVec j) i := fun _ => by
    simp [basisVec, Matrix.mulVec_single]
  rw [hcol 0]
  by_cases hj0 : j = e0
  · subst hj0
    rw [spinBlockGivens, hcov.1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec, Pi.single_apply, soBlockRot,
      mkBlockDiag]
    have hdiv_e0 : e0.1 / 2 = a.1 := by dsimp [e0]; omega
    by_cases hi : i.1 / 2 < m
    · rw [dif_pos hi]
      by_cases hdiv : e0.1 / 2 = i.1 / 2
      · rw [if_pos hdiv]
        have ha : (⟨i.1 / 2, hi⟩ : Fin m) = a := Fin.ext (hdiv.symm.trans hdiv_e0)
        rw [ha, if_pos rfl]
        have hm0 : (⟨e0.1 % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 0 := Fin.ext (by dsimp [e0]; omega)
        rw [hm0]
        rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
        · have hie0 : i = e0 := Fin.ext (by dsimp [e0]; omega)
          have hie1 : i ≠ e1 := fun h => hne (hie0.symm.trans h)
          have him : (⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 0 := Fin.ext hm
          rw [him, if_pos hie0, if_neg hie1]; simp [so2Rot]
        · have hie1 : i = e1 := Fin.ext (by dsimp [e1]; omega)
          have hie0 : i ≠ e0 := fun h => hne (h.symm.trans hie1)
          have him : (⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 1 := Fin.ext hm
          rw [him, if_neg hie0, if_pos hie1]; simp [so2Rot]
      · rw [if_neg hdiv]
        have hie0 : i ≠ e0 := fun h => hdiv (by rw [h])
        have hie1 : i ≠ e1 := fun h => hdiv (by rw [h]; dsimp [e0, e1]; omega)
        rw [if_neg hie0, if_neg hie1]; ring
    · rw [dif_neg hi]
      have hie0 : i ≠ e0 := fun h => hi (by rw [h]; dsimp [e0]; omega)
      have hie1 : i ≠ e1 := fun h => hi (by rw [h]; dsimp [e1]; omega)
      rw [if_neg hie0, if_neg hie1]; ring
  · by_cases hj1 : j = e1
    · subst hj1
      rw [spinBlockGivens, hcov.2]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec, Pi.single_apply, soBlockRot,
        mkBlockDiag]
      have hdiv_e1 : e1.1 / 2 = a.1 := by dsimp [e1]; omega
      by_cases hi : i.1 / 2 < m
      · rw [dif_pos hi]
        by_cases hdiv : e1.1 / 2 = i.1 / 2
        · rw [if_pos hdiv]
          have ha : (⟨i.1 / 2, hi⟩ : Fin m) = a := Fin.ext (hdiv.symm.trans hdiv_e1)
          rw [ha, if_pos rfl]
          have hm1 : (⟨e1.1 % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 1 := Fin.ext (by dsimp [e1]; omega)
          rw [hm1]
          rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
          · have hie0 : i = e0 := Fin.ext (by dsimp [e0]; omega)
            have hie1 : i ≠ e1 := fun h => hne (hie0.symm.trans h)
            have him : (⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 0 := Fin.ext hm
            rw [him, if_pos hie0, if_neg hie1]; simp [so2Rot]
          · have hie1 : i = e1 := Fin.ext (by dsimp [e1]; omega)
            have hie0 : i ≠ e0 := fun h => hne (h.symm.trans hie1)
            have him : (⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 1 := Fin.ext hm
            rw [him, if_neg hie0, if_pos hie1]; simp [so2Rot]
        · rw [if_neg hdiv]
          have hie0 : i ≠ e0 := fun h => hdiv (by rw [h]; dsimp [e0, e1]; omega)
          have hie1 : i ≠ e1 := fun h => hdiv (by rw [h])
          rw [if_neg hie0, if_neg hie1]; ring
      · rw [dif_neg hi]
        have hie0 : i ≠ e0 := fun h => hi (by rw [h]; dsimp [e0]; omega)
        have hie1 : i ≠ e1 := fun h => hi (by rw [h]; dsimp [e1]; omega)
        rw [if_neg hie0, if_neg hie1]; ring
    · rw [hfix j hj0 hj1]
      simp only [basisVec, Pi.single_apply, soBlockRot, mkBlockDiag]
      have hj_ne_a : j.1 / 2 ≠ a.1 := by
        intro hdiv
        rcases Nat.mod_two_eq_zero_or_one j.1 with hm | hm
        · exact hj0 (Fin.ext (by dsimp [e0]; omega))
        · exact hj1 (Fin.ext (by dsimp [e1]; omega))
      by_cases hi : i.1 / 2 < m
      · rw [dif_pos hi]
        by_cases hdiv : j.1 / 2 = i.1 / 2
        · rw [if_pos hdiv]
          have hne_a : (⟨i.1 / 2, hi⟩ : Fin m) ≠ a := fun h => hj_ne_a (hdiv.trans (congrArg Fin.val h))
          rw [if_neg hne_a, so2Rot_zero, Matrix.one_apply]
          by_cases hij : i = j
          · subst hij; rw [if_pos rfl, if_pos rfl]
          · have hmne : i.1 % 2 ≠ j.1 % 2 := fun h => hij (Fin.ext (by omega))
            rw [if_neg hij, if_neg (fun h => hmne (congrArg Fin.val h))]
        · rw [if_neg hdiv, if_neg (fun h => hdiv (by rw [h]))]
      · rw [dif_neg hi]

/-- **Exact Double-Cover Projection:** Under `spinCoverHom M : CompactSpin M →* CompactSO M`,
the explicit Clifford element `spinBlockRot hM θ` projects identically to `soBlockRot hM θ`. -/
theorem spinCoverHom_spinBlockRot {m M : ℕ} (hM : 2 * m ≤ M) (θ : Fin m → ℝ) :
    (spinCoverHom M (spinBlockRot hM θ)).1.1 = soBlockRot hM θ := by
  have hlist : ∀ L : List (Fin m), L.Nodup →
      (spinCoverHom M ((L.map (fun a => spinBlockGivens hM a (θ a))).prod)).1.1 =
        soBlockRot hM (fun b => if b ∈ L then θ b else 0) := by
    intro L hnd
    induction L with
    | nil =>
      simp only [List.map_nil, List.prod_nil, map_one, List.not_mem_nil, ↓reduceIte]
      exact (soBlockRot_zero hM).symm
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons, map_mul]
      change (spinCoverHom M (spinBlockGivens hM a (θ a))).1.1 *
        (spinCoverHom M ((t.map (fun b => spinBlockGivens hM b (θ b))).prod)).1.1 = _
      rw [spinCoverHom_spinBlockGivens_eq, ih hnd.2, ← soBlockRot_add]
      congr 1; funext b
      by_cases hba : b = a
      · subst hba; simp [hnd.1]
      · simp [hba]
  have h := hlist (List.finRange m) (List.nodup_finRange m)
  unfold spinBlockRot
  rw [h]; congr 1; funext b; simp [List.mem_finRange]

/-! ### 3. Faithful `Z(CompactSpin M)` Center Evaluations Across All Four Families -/

/-- **Integer `2π k` Loop in `Spin(M)`:** Rotating each block by `2π k_a` yields
`(spinNegOne M) ^ (∑ k_a) ∈ Z(CompactSpin M)`, directly reading off `w₂ = ∑ k_a (mod 2)`. -/
theorem spinBlockRot_two_pi_int {m M : ℕ} (hM : 2 * m ≤ M) (h2 : 2 ≤ M) (k : Fin m → ℤ) :
    spinBlockRot hM (fun a => 2 * π * (k a : ℝ)) = (spinNegOne M h2) ^ (∑ a : Fin m, k a) := by
  unfold spinBlockRot
  have hlist : ∀ L : List (Fin m),
      (L.map (fun a => spinBlockGivens hM a (2 * π * (k a : ℝ)))).prod =
        (spinNegOne M h2) ^ (L.map k).sum := by
    intro L; induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, ih,
        spinBlockGivens_two_pi_int hM h2 a, _root_.zpow_add]
  rw [hlist, ← List.sum_toFinset _ (List.nodup_finRange m)]
  have hto : (List.finRange m).toFinset = Finset.univ := by
    ext x; simp
  rw [hto]

/-- Any integer `2π k` loop with even total flux `Even (∑ k_a)` lifts trivially to `1 ∈ CompactSpin M`. -/
theorem spinBlockRot_two_pi_int_eq_one_of_even {m M : ℕ} (hM : 2 * m ≤ M) (h2 : 2 ≤ M)
    (k : Fin m → ℤ) (heven : Even (∑ a : Fin m, k a)) :
    spinBlockRot hM (fun a => 2 * π * (k a : ℝ)) = 1 := by
  rw [spinBlockRot_two_pi_int hM h2 k]
  rcases heven with ⟨q, hq⟩
  have h2q : ∑ a : Fin m, k a = 2 * q := by linarith
  rw [h2q, _root_.zpow_mul, show spinNegOne M h2 ^ (2 : ℤ) = 1 from by
    simpa [sq] using spinNegOne_sq h2, _root_.one_zpow]

/-- **Uniform Half-Flux `π n` in `Spin(2m)` (`PSO(4k + 2)`):** Rotating every block by `π n` yields
`(volElem m) ^ n ∈ Z(CompactSpin (2m))`, reading off the full `ℤ₄` flux `n mod 4` when `m = 2k + 1`. -/
theorem spinBlockRot_pi_uniform (m : ℕ) (n : ℤ) :
    spinBlockRot (le_refl (2 * m)) (fun _ => π * (n : ℝ)) = (volElem m) ^ n := by
  unfold spinBlockRot volElem
  have hfn : (fun a : Fin m => spinBlockGivens (le_refl (2 * m)) a (π * (n : ℝ))) =
      fun a => (basisPair m a) ^ n := funext fun a => spinBlockGivens_pi_int a n
  rw [hfn]
  have hcomm : ∀ a b : Fin m, basisPair m a * basisPair m b = basisPair m b * basisPair m a := by
    intro a b
    rw [← spinBlockGivens_pi_basisPair a, ← spinBlockGivens_pi_basisPair b]
    exact spinBlockGivens_commute (le_refl (2 * m)) a b π π
  have hpow : ∀ L : List (Fin m),
      (L.map (fun a => (basisPair m a) ^ n)).prod = ((L.map (basisPair m)).prod) ^ n := by
    intro L; induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      have hc : Commute (basisPair m a) ((t.map (basisPair m)).prod) := by
        change basisPair m a * (t.map (basisPair m)).prod = (t.map (basisPair m)).prod * basisPair m a
        clear ih; induction t with
        | nil => simp
        | cons b s ihs =>
          simp only [List.map_cons, List.prod_cons]
          rw [← mul_assoc, hcomm a b, mul_assoc, ihs, ← mul_assoc]
      exact (hc.mul_zpow n).symm
  exact hpow (List.finRange m)

/-- **Chiral-Split Half-Flux in `Spin(4k)` (`PSO(4k)`):** Placing `π(n_s - n_c)` on block `0` and
`π(n_s + n_c)` on blocks `1, …, 2k - 1` yields the exact `Z(Spin(4k)) ≅ ℤ₂ × ℤ₂` center element
`(spinNegOne (4k)) ^ n_c * (volElem (2k)) ^ (n_s + n_c)`, reading off BOTH independent `ℤ₂` fluxes
`n_s (mod 2)` and `n_c (mod 2)`. -/
theorem spinBlockRot_pi_pso4k {k : ℕ} (hk : 1 ≤ k) (n_s n_c : ℤ) :
    spinBlockRot (le_refl (2 * (2 * k)))
      (fun a : Fin (2 * k) =>
        if a.1 = 0 then π * ((n_s - n_c : ℤ) : ℝ) else π * ((n_s + n_c : ℤ) : ℝ)) =
      (spinNegOne (2 * (2 * k)) (by omega)) ^ n_c * (volElem (2 * k)) ^ (n_s + n_c) := by
  have hsplit :
      (fun a : Fin (2 * k) =>
        if a.1 = 0 then π * ((n_s - n_c : ℤ) : ℝ) else π * ((n_s + n_c : ℤ) : ℝ)) =
      (fun a : Fin (2 * k) => if a.1 = 0 then 2 * π * ((-n_c : ℤ) : ℝ) else 0) +
      (fun _ : Fin (2 * k) => π * ((n_s + n_c : ℤ) : ℝ)) := by
    funext a; simp only [Pi.add_apply]
    split_ifs <;> push_cast <;> ring
  rw [hsplit, spinBlockRot_add, spinBlockRot_pi_uniform]
  congr 1
  have hfirst :
      (fun a : Fin (2 * k) => if a.1 = 0 then 2 * π * ((-n_c : ℤ) : ℝ) else 0) =
      fun a : Fin (2 * k) => 2 * π * ((if a.1 = 0 then -n_c else 0 : ℤ) : ℝ) := by
    funext a; split_ifs <;> simp
  rw [hfirst, spinBlockRot_two_pi_int (le_refl (2 * (2 * k))) (by omega)]
  have hsum : (∑ a : Fin (2 * k), if a.1 = 0 then -n_c else 0) = -n_c := by
    let a0 : Fin (2 * k) := ⟨0, by omega⟩
    rw [Finset.sum_eq_single a0]
    · simp [a0]
    · intro b _ hb; have hne : b.1 ≠ 0 := fun h => hb (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ a0) h
  rw [hsum, _root_.zpow_neg]
  have hinv : (spinNegOne (2 * (2 * k)) (by omega))⁻¹ = spinNegOne (2 * (2 * k)) (by omega) :=
    inv_eq_of_mul_eq_one_right (spinNegOne_sq (by omega))
  rw [← _root_.inv_zpow, hinv]

private lemma zpow_eq_pow_zmod_val {G : Type*} [Group G] {d : ℕ} [NeZero d] (hd0 : 0 < d)
    (g : G) (hg : g ^ d = 1) (z : ℤ) :
    g ^ (z : ZMod d).val = g ^ z := by
  have hdZ : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd0
  have hnn : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z (ne_of_gt hdZ)
  have hltZ : z % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos z hdZ
  have hlt : (z % (d : ℤ)).toNat < d := by omega
  have hmod : (z : ZMod d).val = (z % (d : ℤ)).toNat := by
    have hcast : (((z % (d : ℤ)).toNat : ℕ) : ZMod d) = (z : ZMod d) := by
      have hzmod : ((z % (d : ℤ) : ℤ) : ZMod d) = (z : ZMod d) := by
        rw [← Int.emod_add_mul_ediv z (d : ℤ)]; push_cast; simp
      rw [← hzmod, ← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    rw [← hcast, ZMod.val_natCast_of_lt hlt]
  have hdiv : z = (z % (d : ℤ)) + (d : ℤ) * (z / (d : ℤ)) := (Int.emod_add_mul_ediv z (d : ℤ)).symm
  conv_rhs => rw [hdiv, _root_.zpow_add, _root_.zpow_mul,
    show g ^ (d : ℤ) = 1 from by exact_mod_cast hg, _root_.one_zpow, mul_one,
    ← Int.toNat_of_nonneg hnn, _root_.zpow_natCast]
  rw [hmod]

/-- Under `centerEquivZMod2 : Z(Spin(n)) ≃* ℤ₂` (`n ≥ 3` odd), the `SO(n)` `Spin`-cocycle element
`(spinNegOne n) ^ k` maps faithfully to `(k : ZMod 2)`, reading off `w₂`. -/
theorem centerEquivZMod2_soOdd_cocycle {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k : ℤ) :
    let hmem : (spinNegOne n (by omega)) ^ k ∈ Subgroup.center (CompactSpin n) :=
      Subgroup.zpow_mem _ ((mem_center_spin_odd hn hodd _).mpr (Or.inr rfl)) _
    (centerEquivZMod2 hn hodd ⟨_, hmem⟩).toAdd = (k : ZMod 2) := by
  intro hmem
  let e := centerEquivZMod2 hn hodd
  apply Multiplicative.ofAdd.injective
  change e ⟨_, hmem⟩ = Multiplicative.ofAdd (k : ZMod 2)
  apply e.symm.injective
  rw [MulEquiv.symm_apply_apply]
  apply Subtype.ext
  exact (zpow_eq_pow_zmod_val (by omega : 0 < 2) (spinNegOne n (by omega))
    (by simpa [sq] using spinNegOne_sq (by omega)) k).symm

/-- Under `centerEquivZMod4 : Z(Spin(4k + 2)) ≃* ℤ₄` (`k ≥ 1`), the `PSO(4k + 2)` `Spin`-cocycle
element `(volElem (2k + 1)) ^ n` maps faithfully to `(n : ZMod 4)`, reading off the full `ℤ₄` flux. -/
theorem centerEquivZMod4_pso4kPlus2_cocycle {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    let hmem : (volElem (2 * k + 1)) ^ n ∈ Subgroup.center (CompactSpin (2 * (2 * k + 1))) :=
      Subgroup.zpow_mem _
        ((mem_center_spin_even (by omega) _).mpr (Or.inr (Or.inr (Or.inl rfl)))) _
    (centerEquivZMod4 (k := 2 * k + 1) (by omega) ⟨k, by omega⟩ ⟨_, hmem⟩).toAdd = (n : ZMod 4) := by
  intro hmem
  let e := centerEquivZMod4 (k := 2 * k + 1) (by omega) ⟨k, by omega⟩
  apply Multiplicative.ofAdd.injective
  change e ⟨_, hmem⟩ = Multiplicative.ofAdd (n : ZMod 4)
  apply e.symm.injective
  rw [MulEquiv.symm_apply_apply]
  apply Subtype.ext
  exact (zpow_eq_pow_zmod_val (by omega : 0 < 4) (volElem (2 * k + 1)) (volElem_pow_four _) n).symm

/-- Under `centerEquivKlein4 : Z(Spin(4k)) ≃* ℤ₂ × ℤ₂`, the `PSO(4k)` `Spin`-cocycle element
`(spinNegOne (4k)) ^ n_c * (volElem (2k)) ^ (n_s + n_c)` maps to
`((n_c : ZMod 2), (n_s + n_c : ZMod 2))`, faithfully determining BOTH `(n_s : ZMod 2)` and
`(n_c : ZMod 2)`. -/
theorem centerEquivKlein4_pso4k_cocycle {k : ℕ} (hk : 1 ≤ k) (n_s n_c : ℤ) :
    let hmem : (spinNegOne (2 * (2 * k)) (by omega)) ^ n_c * (volElem (2 * k)) ^ (n_s + n_c) ∈
        Subgroup.center (CompactSpin (2 * (2 * k))) :=
      Subgroup.mul_mem _
        (Subgroup.zpow_mem _ ((mem_center_spin_even (by omega) _).mpr (Or.inr (Or.inl rfl))) _)
        (Subgroup.zpow_mem _ ((mem_center_spin_even (by omega) _).mpr (Or.inr (Or.inr (Or.inl rfl)))) _)
    let pair := (centerEquivKlein4 (k := 2 * k) (by omega) ⟨k, by omega⟩ ⟨_, hmem⟩).toAdd
    pair = ((n_c : ZMod 2), ((n_s + n_c : ℤ) : ZMod 2)) ∧
    pair.1 = (n_c : ZMod 2) ∧
    pair.1 + pair.2 = (n_s : ZMod 2) := by
  intro hmem pair
  let e := centerEquivKlein4 (k := 2 * k) (by omega) ⟨k, by omega⟩
  have hpair : pair = ((n_c : ZMod 2), ((n_s + n_c : ℤ) : ZMod 2)) := by
    apply Multiplicative.ofAdd.injective
    change e ⟨_, hmem⟩ = Multiplicative.ofAdd ((n_c : ZMod 2), ((n_s + n_c : ℤ) : ZMod 2))
    apply e.symm.injective
    rw [MulEquiv.symm_apply_apply]
    apply Subtype.ext
    have h1 := zpow_eq_pow_zmod_val (by omega : 0 < 2) (spinNegOne (2 * (2 * k)) (by omega))
      (by simpa [sq] using spinNegOne_sq (by omega)) n_c
    have h2 := zpow_eq_pow_zmod_val (by omega : 0 < 2) (volElem (2 * k))
      (volElem_sq_of_even ⟨k, by omega⟩) (n_s + n_c)
    exact (congrArg₂ (· * ·) h1 h2).symm
  refine ⟨hpair, by rw [hpair], ?_⟩
  rw [hpair]; simp only
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc (n_c : ZMod 2) + ((n_s + n_c : ℤ) : ZMod 2)
      = (n_s : ZMod 2) + (2 : ZMod 2) * (n_c : ZMod 2) := by push_cast; ring
    _ = (n_s : ZMod 2) := by rw [h2, zero_mul, add_zero]

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
