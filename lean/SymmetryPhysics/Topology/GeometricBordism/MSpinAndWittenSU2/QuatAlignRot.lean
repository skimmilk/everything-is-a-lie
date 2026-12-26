/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.WittenSU2Spin4Map
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.SOActThomSwap
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.MSpinSpectrum

/-!
# Quaternionic Coordinate Alignment in `SO(N + 4(k0 + 1))` and 4-Fold Spinor Identification

Builds the continuous rotation path `quatAlignRotPath N k0 : C(I, SO(N + 4(k0 + 1)))` from `1`
to `quatAlignRot N k0`, aligning the real coordinates `(e_N, e_{N+(k0+1)}, e_{N+2(k0+1)},
e_{N+3(k0+1)})` of `quatToRealEquiv (k0 + 1) (quatRightMul (quatSphereBasepoint k0) c)` with the
standard 4-step stabilization slots `(e_N, e_{N+1}, e_{N+2}, e_{N+3})`:

- `quatAlignRot_mulVec_add`: aligns the vector sum `(v, z₀ · c)` with 4-fold `snocPad`.
- `quatAlignRot_blockStiefel`: aligns `blockStiefel F (quatFrame k0 z₀)` with 4-fold
  `stabilizeStiefel F`.
- `spinorTensorUnit_vac4_eq_four_step`: identifies tensoring with `vacSpinor 4` with 4-fold
  `spinorStepEmbed`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped BigOperators Classical Quaternion RealInnerProductSpace unitInterval Topology
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Thom
  SymmetryPhysics.Topology.GeometricBordism.Tangential SymmetryPhysics.Topology.GeometricBordism.Theta
  SymmetryPhysics.Topology.GeometricBordism.StableHomotopy
  SymmetryPhysics.Topology.GeometricBordism.QuatProj SymmetryPhysics.Topology.GeometricBordism.MSpinSpec

namespace SymmetryPhysics.Topology.GeometricBordism.WittenSU2

/-- Continuous path in `SO(N + 4 * (k0 + 1))` aligning `e_{N + a * (k0 + 1)} ↦ e_{N + a}` (`a < 4`). -/
def quatAlignRotPath (N k0 : ℕ) : C(I, Matrix.specialOrthogonalGroup (Fin (N + 4 * (k0 + 1))) ℝ) :=
  if hk0 : 0 < k0 then
    have h1 : (⟨N + 1, by omega⟩ : Fin (N + 4 * (k0 + 1))) ≠ ⟨N + (k0 + 1), by omega⟩ :=
      fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have h2 : (⟨N + 2, by omega⟩ : Fin (N + 4 * (k0 + 1))) ≠ ⟨N + 2 * (k0 + 1), by omega⟩ :=
      fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have h3 : (⟨N + 3, by omega⟩ : Fin (N + 4 * (k0 + 1))) ≠ ⟨N + 3 * (k0 + 1), by omega⟩ :=
      fun h => by have := congrArg Fin.val h; dsimp at this; omega
    let r1 : C(I, Matrix.specialOrthogonalGroup (Fin (N + 4 * (k0 + 1))) ℝ) :=
      ⟨fun t => planarRot _ _ h1 (-(Real.pi / 2) * t.1), (continuous_planarRot _ _ h1).comp (continuous_const.mul continuous_subtype_val)⟩
    let r2 : C(I, Matrix.specialOrthogonalGroup (Fin (N + 4 * (k0 + 1))) ℝ) :=
      ⟨fun t => planarRot _ _ h2 (-(Real.pi / 2) * t.1), (continuous_planarRot _ _ h2).comp (continuous_const.mul continuous_subtype_val)⟩
    let r3 : C(I, Matrix.specialOrthogonalGroup (Fin (N + 4 * (k0 + 1))) ℝ) :=
      ⟨fun t => planarRot _ _ h3 (-(Real.pi / 2) * t.1), (continuous_planarRot _ _ h3).comp (continuous_const.mul continuous_subtype_val)⟩
    ⟨fun t => r3 t * (r2 t * r1 t), r3.continuous.mul (r2.continuous.mul r1.continuous)⟩
  else ContinuousMap.const I 1

def quatAlignRot (N k0 : ℕ) : Matrix.specialOrthogonalGroup (Fin (N + 4 * (k0 + 1))) ℝ :=
  quatAlignRotPath N k0 1

lemma quatAlignRotPath_zero (N k0 : ℕ) : quatAlignRotPath N k0 0 = 1 := by
  unfold quatAlignRotPath; split_ifs with hk0
  · dsimp only [ContinuousMap.coe_mk]; simp only [Set.Icc.coe_zero, mul_zero, planarRot_zero, mul_one]
  · rfl

private lemma planarRot_neg_half_pi_mulVec {M : ℕ} {i j : Fin M} (hij : i ≠ j) (w : EuclideanSpace ℝ (Fin M)) (r : Fin M) :
    ((planarRot i j hij (-(Real.pi / 2))).1 *ᵥ w) r =
      if r = i then w j else if r = j then -(w i) else w r := by
  change (planarRotMat i j (-(Real.pi / 2)) *ᵥ w) r = _
  rw [planarRotMat_mulVec i j hij, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
  split_ifs <;> ring

lemma snocPad_apply_val {M M' : ℕ} (h : M + 1 ≤ M') (u : EuclideanSpace ℝ (Fin M)) (x : ℝ) (r : Fin M') :
    snocPad h u x r = if hr : r.1 < M then u ⟨r.1, hr⟩ else if r.1 = M then x else 0 := by
  simp only [snocPad, padEuclid_apply]
  by_cases h1 : r.1 < M + 1
  · rw [dif_pos h1]
    by_cases hr : r.1 < M
    · rw [dif_pos hr]
      have : (⟨r.1, h1⟩ : Fin (M + 1)) = (⟨r.1, hr⟩ : Fin M).castSucc := Fin.ext rfl
      change Fin.snoc (α := fun _ => ℝ) (fun j => u j) x ⟨r.1, h1⟩ = _
      rw [this, Fin.snoc_castSucc]
    · have heq : r.1 = M := by omega
      rw [dif_neg hr, if_pos heq]
      have : (⟨r.1, h1⟩ : Fin (M + 1)) = Fin.last M := Fin.ext heq
      change Fin.snoc (α := fun _ => ℝ) (fun j => u j) x ⟨r.1, h1⟩ = _
      rw [this, Fin.snoc_last]
  · rw [dif_neg h1, dif_neg (by omega), if_neg (by omega)]

lemma snocPad4_apply {N k0 : ℕ} (v : EuclideanSpace ℝ (Fin N)) (a0 a1 a2 a3 : ℝ)
    (r : Fin (N + 4 * (k0 + 1))) :
    snocPad (by omega : N + 3 + 1 ≤ N + 4 * (k0 + 1))
      (snocPad le_rfl (snocPad le_rfl (snocPad le_rfl v a0) a1) a2) a3 r =
    if hr : r.1 < N then v ⟨r.1, hr⟩
    else if r.1 = N then a0 else if r.1 = N + 1 then a1
    else if r.1 = N + 2 then a2 else if r.1 = N + 3 then a3 else 0 := by
  rw [snocPad_apply_val]; by_cases h3 : r.1 < N + 3
  · rw [dif_pos h3, snocPad_apply_val]; by_cases h2 : r.1 < N + 2
    · rw [dif_pos h2, snocPad_apply_val]; by_cases h1 : r.1 < N + 1
      · rw [dif_pos h1, snocPad_apply_val]; by_cases h0 : r.1 < N
        · rw [dif_pos h0, dif_pos h0]
        · rw [dif_neg h0, dif_neg h0, if_pos (by dsimp; omega), if_pos (by omega)]
      · rw [dif_neg h1, if_pos (by dsimp; omega), dif_neg (by omega), if_neg (by omega), if_pos (by omega)]
    · rw [dif_neg h2, if_pos (by dsimp; omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · rw [dif_neg h3]; by_cases h3e : r.1 = N + 3
    · rw [if_pos h3e, dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · rw [if_neg h3e, dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma quatAlignRot_mulVec_add (N k0 : ℕ) (v : EuclideanSpace ℝ (Fin N)) (c : ℍ) :
    soActVec (quatAlignRot N k0)
        ((EuclideanSpace.equiv (Fin (N + 4 * (k0 + 1))) ℝ).symm
          (Fin.addCases (fun i => v i) (fun j => quatToRealEquiv (k0 + 1) (quatRightMul (quatSphereBasepoint k0).1 c) j))) =
      snocPad (by omega : N + 3 + 1 ≤ N + 4 * (k0 + 1))
        (snocPad le_rfl (snocPad le_rfl (snocPad le_rfl v (Quaternion.linearIsometryEquivTuple c 0))
          (Quaternion.linearIsometryEquivTuple c 1)) (Quaternion.linearIsometryEquivTuple c 2))
        (Quaternion.linearIsometryEquivTuple c 3) := by
  let w0 : EuclideanSpace ℝ (Fin (N + 4 * (k0 + 1))) := (EuclideanSpace.equiv _ ℝ).symm
    (Fin.addCases (fun i => v i) (fun j => quatToRealEquiv (k0 + 1) (quatRightMul (quatSphereBasepoint k0).1 c) j))
  have hw0_lt : ∀ {r : Fin (N + 4 * (k0 + 1))} (hr : r.1 < N), w0 r = v ⟨r.1, hr⟩ := fun {r} hr => by
    refine (congrArg w0 (Fin.ext rfl : r = Fin.castAdd (4 * (k0 + 1)) ⟨r.1, hr⟩)).trans ?_
    change Fin.addCases (motive := fun _ => ℝ) (fun i => v i) (fun j => quatToRealEquiv (k0 + 1) (quatRightMul (quatSphereBasepoint k0).1 c) j)
      (Fin.castAdd (4 * (k0 + 1)) ⟨r.1, hr⟩) = _
    exact Fin.addCases_left ⟨r.1, hr⟩
  have hw0_ge : ∀ {r : Fin (N + 4 * (k0 + 1))} (hr : N ≤ r.1),
      w0 r = if (r.1 - N) % (k0 + 1) = 0 then
        Quaternion.linearIsometryEquivTuple c ⟨(r.1 - N) / (k0 + 1), Nat.div_lt_of_lt_mul (by omega)⟩ else 0 := fun {r} hr => by
    have hlt4 : r.1 - N < 4 * (k0 + 1) := by omega
    have heq : w0 r = quatToRealEquiv (k0 + 1) (quatRightMul (quatSphereBasepoint k0).1 c) ⟨r.1 - N, hlt4⟩ := by
      refine (congrArg w0 (Fin.ext (by dsimp; omega) : r = Fin.natAdd N ⟨r.1 - N, hlt4⟩)).trans ?_
      change Fin.addCases (motive := fun _ => ℝ) (fun i => v i) (fun j => quatToRealEquiv (k0 + 1) (quatRightMul (quatSphereBasepoint k0).1 c) j)
        (Fin.natAdd N ⟨r.1 - N, hlt4⟩) = _
      exact Fin.addCases_right ⟨r.1 - N, hlt4⟩
    rw [heq]
    change Quaternion.linearIsometryEquivTuple ((quatSphereBasepoint k0).1 (finProdFinEquiv.symm ⟨r.1 - N, hlt4⟩).2 * c)
      (finProdFinEquiv.symm ⟨r.1 - N, hlt4⟩).1 = _
    have hdiv : (finProdFinEquiv.symm (⟨r.1 - N, hlt4⟩ : Fin (4 * (k0 + 1)))).1 =
        ⟨(r.1 - N) / (k0 + 1), Nat.div_lt_of_lt_mul (by linarith)⟩ := Fin.ext (by simp [finProdFinEquiv_symm_apply])
    have hmod : (finProdFinEquiv.symm (⟨r.1 - N, hlt4⟩ : Fin (4 * (k0 + 1)))).2 =
        ⟨(r.1 - N) % (k0 + 1), Nat.mod_lt _ (Nat.succ_pos k0)⟩ := Fin.ext (by simp [finProdFinEquiv_symm_apply])
    rw [hdiv, hmod]; by_cases hm : (r.1 - N) % (k0 + 1) = 0
    · rw [if_pos hm, show (⟨(r.1 - N) % (k0 + 1), Nat.mod_lt _ (Nat.succ_pos k0)⟩ : Fin (k0 + 1)) = 0 from Fin.ext hm]
      simp [quatSphereBasepoint]
    · rw [if_neg hm]
      have hne : (⟨(r.1 - N) % (k0 + 1), Nat.mod_lt _ (Nat.succ_pos k0)⟩ : Fin (k0 + 1)) ≠ 0 :=
        fun h => hm (congrArg Fin.val h)
      have hz : ((quatSphereBasepoint k0).1 ⟨(r.1 - N) % (k0 + 1), Nat.mod_lt _ (Nat.succ_pos k0)⟩) * c = 0 := by
        change (Pi.single (M := fun _ : Fin (k0 + 1) => ℍ) 0 (1 : ℍ) ⟨(r.1 - N) % (k0 + 1), _⟩) * c = 0
        rw [Pi.single_eq_of_ne hne, zero_mul]
      rw [hz, map_zero]; rfl
  ext r; rw [snocPad4_apply]; change ((quatAlignRot N k0).1 *ᵥ w0) r = _
  unfold quatAlignRot quatAlignRotPath; by_cases hk0 : 0 < k0
  · rw [dif_pos hk0]; dsimp only [ContinuousMap.coe_mk]
    let M := N + 4 * (k0 + 1)
    have h1 : (⟨N + 1, by omega⟩ : Fin M) ≠ ⟨N + (k0 + 1), by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have h2 : (⟨N + 2, by omega⟩ : Fin M) ≠ ⟨N + 2 * (k0 + 1), by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have h3 : (⟨N + 3, by omega⟩ : Fin M) ≠ ⟨N + 3 * (k0 + 1), by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp only [Set.Icc.coe_one, mul_one, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
    let w1 : EuclideanSpace ℝ (Fin M) := (EuclideanSpace.equiv (Fin M) ℝ).symm ((planarRot _ _ h1 (-(Real.pi / 2))).1 *ᵥ w0)
    let w2 : EuclideanSpace ℝ (Fin M) := (EuclideanSpace.equiv (Fin M) ℝ).symm ((planarRot _ _ h2 (-(Real.pi / 2))).1 *ᵥ w1)
    have hw1 : ∀ a : Fin M, w1 a = if a = ⟨N + 1, by omega⟩ then w0 ⟨N + (k0 + 1), by omega⟩
        else if a = ⟨N + (k0 + 1), by omega⟩ then -(w0 ⟨N + 1, by omega⟩) else w0 a := fun a => planarRot_neg_half_pi_mulVec h1 w0 a
    have hw2 : ∀ a : Fin M, w2 a = if a = ⟨N + 2, by omega⟩ then w1 ⟨N + 2 * (k0 + 1), by omega⟩
        else if a = ⟨N + 2 * (k0 + 1), by omega⟩ then -(w1 ⟨N + 2, by omega⟩) else w1 a := fun a => planarRot_neg_half_pi_mulVec h2 w1 a
    change ((planarRot _ _ h3 (-(Real.pi / 2))).1 *ᵥ w2) r = _
    rw [planarRot_neg_half_pi_mulVec h3 w2 r]
    have hw0_at : ∀ a : Fin 4, w0 ⟨N + a.1 * (k0 + 1), by have := a.2; nlinarith⟩ = Quaternion.linearIsometryEquivTuple c a := fun a => by
      rw [hw0_ge (by dsimp; omega)]; simp only [Nat.add_sub_cancel_left, Nat.mul_mod_left, ↓reduceIte]
      exact congrArg (Quaternion.linearIsometryEquivTuple c) (Fin.ext (Nat.mul_div_cancel a.1 (Nat.succ_pos k0)))
    have hw0_1 : w0 ⟨N + 1, by omega⟩ = 0 := by
      rw [hw0_ge (by dsimp; omega)]; simp [Nat.mod_eq_of_lt (by omega : 1 < k0 + 1)]
    have hw0_2 : w1 ⟨N + 2, by omega⟩ = 0 := by
      rw [hw1]; split_ifs with h21 h2k
      · exfalso; have := congrArg Fin.val h21; dsimp at this; omega
      · rw [hw0_1, neg_zero]
      · rw [hw0_ge (by dsimp; omega)]; simp only [Nat.add_sub_cancel_left]
        have hne : 2 ≠ k0 + 1 := fun h => h2k (Fin.ext (by dsimp; omega))
        by_cases hlt2 : 2 < k0 + 1
        · rw [if_neg (by rw [Nat.mod_eq_of_lt hlt2]; omega)]
        · omega
    have hw2_3 : w2 ⟨N + 3, by omega⟩ = 0 := by
      rw [hw2]; split_ifs with h32 h3k
      · exfalso; have := congrArg Fin.val h32; dsimp at this; omega
      · rw [hw0_2, neg_zero]
      · rw [hw1]; split_ifs with h31 h3k1
        · exfalso; have := congrArg Fin.val h31; dsimp at this; omega
        · rw [hw0_1, neg_zero]
        · rw [hw0_ge (by dsimp; omega)]; simp only [Nat.add_sub_cancel_left]
          have hne1 : 3 ≠ k0 + 1 := fun h => h3k1 (Fin.ext (by dsimp; omega))
          have hne2 : 3 ≠ 2 * (k0 + 1) := fun h => h3k (Fin.ext (by dsimp; omega))
          rw [if_neg]; intro hm; obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hm
          have hq2 : q ≤ 2 := by nlinarith
          interval_cases q <;> omega
    have hne : ∀ {a b : Fin M}, a.1 ≠ b.1 → a ≠ b := fun h h' => h (congrArg Fin.val h')
    by_cases hrN : r.1 < N
    · rw [dif_pos hrN, if_neg (hne (by dsimp; omega)), if_neg (hne (by dsimp; omega)), hw2, if_neg (hne (by dsimp; omega)),
        if_neg (hne (by dsimp; omega)), hw1, if_neg (hne (by dsimp; omega)), if_neg (hne (by dsimp; omega)), hw0_lt hrN]
    · rw [dif_neg hrN]
      by_cases h0 : r.1 = N
      · rw [if_pos h0, if_neg (hne (by dsimp; omega)), if_neg (hne (by dsimp; omega)), hw2, if_neg (hne (by dsimp; omega)),
          if_neg (hne (by dsimp; omega)), hw1, if_neg (hne (by dsimp; omega)), if_neg (hne (by dsimp; omega))]
        rw [show r = ⟨N + (0 : Fin 4).1 * (k0 + 1), by omega⟩ from Fin.ext (by simp [h0])]
        exact hw0_at 0
      · by_cases h1r : r.1 = N + 1
        · rw [if_neg h0, if_pos h1r, if_neg (hne (by dsimp; omega)), if_neg (hne (by dsimp; omega)), hw2,
            if_neg (hne (by dsimp; omega)), if_neg (hne (by dsimp; omega)), hw1, if_pos (Fin.ext h1r)]
          simpa using hw0_at 1
        · by_cases h2r : r.1 = N + 2
          · rw [if_neg h0, if_neg h1r, if_pos h2r, if_neg (hne (by dsimp; omega)), if_neg (hne (by dsimp; omega)), hw2,
              if_pos (Fin.ext h2r), hw1, if_neg (hne (by dsimp; omega)), if_neg (hne (by dsimp; omega))]
            simpa using hw0_at 2
          · by_cases h3r : r.1 = N + 3
            · rw [if_neg h0, if_neg h1r, if_neg h2r, if_pos h3r, if_pos (Fin.ext h3r), hw2,
                if_neg (hne (by dsimp; omega)), if_neg (hne (by dsimp; omega)), hw1, if_neg (hne (by dsimp; omega)), if_neg (hne (by dsimp; omega))]
              simpa using hw0_at 3
            · rw [if_neg h0, if_neg h1r, if_neg h2r, if_neg h3r, if_neg (hne h3r)]
              by_cases h3k : r = ⟨N + 3 * (k0 + 1), by omega⟩
              · rw [if_pos h3k, hw2_3, neg_zero]
              · rw [if_neg h3k, hw2, if_neg (hne h2r)]
                by_cases h2k : r = ⟨N + 2 * (k0 + 1), by omega⟩
                · rw [if_pos h2k, hw0_2, neg_zero]
                · rw [if_neg h2k, hw1, if_neg (hne h1r)]
                  by_cases h1k : r = ⟨N + (k0 + 1), by omega⟩
                  · rw [if_pos h1k, hw0_1, neg_zero]
                  · rw [if_neg h1k, hw0_ge (by omega), if_neg]
                    intro hm; obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hm
                    have hsub : r.1 - N < 4 * (k0 + 1) := by omega
                    have hq3 : q ≤ 3 := by nlinarith
                    interval_cases q
                    · exact h0 (by omega)
                    · exact h1k (Fin.ext (by dsimp; omega))
                    · exact h2k (Fin.ext (by dsimp; omega))
                    · exact h3k (Fin.ext (by dsimp; omega))
  · have hk0z : k0 = 0 := by omega
    subst hk0z; rw [dif_neg (by omega)]; simp only [ContinuousMap.const_apply, OneMemClass.coe_one, Matrix.one_mulVec]
    by_cases hrN : r.1 < N
    · rw [dif_pos hrN, hw0_lt hrN]
    · rw [dif_neg hrN, hw0_ge (by omega)]; simp only [zero_add, Nat.mod_one, ↓reduceIte, Nat.div_one]
      by_cases h0 : r.1 = N
      · rw [if_pos h0]; exact congrArg (Quaternion.linearIsometryEquivTuple c) (Fin.ext (by dsimp; omega))
      · rw [if_neg h0]; by_cases h1 : r.1 = N + 1
        · rw [if_pos h1]; exact congrArg (Quaternion.linearIsometryEquivTuple c) (Fin.ext (by dsimp; omega))
        · rw [if_neg h1]; by_cases h2 : r.1 = N + 2
          · rw [if_pos h2]; exact congrArg (Quaternion.linearIsometryEquivTuple c) (Fin.ext (by dsimp; omega))
          · rw [if_neg h2, if_pos (by omega)]; exact congrArg (Quaternion.linearIsometryEquivTuple c) (Fin.ext (by dsimp; omega))

private lemma stabilizeStiefel_apply {k N N' : ℕ} (hNN' : N + 1 ≤ N') (F : Stiefel k N)
    (i : Fin N') (a : Fin (k + 1)) :
    (stabilizeStiefel hNN' F).1 i a =
      if ha : a.1 < k then if hi : i.1 < N then F.1 ⟨i.1, hi⟩ ⟨a.1, ha⟩ else 0
      else if i.1 = N then 1 else 0 := by
  change Fin.lastCases (motive := fun _ => ℝ) (if i.1 = N then 1 else 0)
    (fun a' => if hi : i.1 < N then F.1 ⟨i.1, hi⟩ a' else 0) a = _
  refine Fin.lastCases ?_ (fun a' => ?_) a
  · simp
  · simp [a'.2]

private lemma stabilizeStiefel4_apply {k N k0 : ℕ} (F : Stiefel k N)
    (i : Fin (N + 4 * (k0 + 1))) (a : Fin (k + 4)) :
    (stabilizeStiefel (by omega : N + 3 + 1 ≤ N + 4 * (k0 + 1))
      (stabilizeStiefel le_rfl (stabilizeStiefel le_rfl (stabilizeStiefel le_rfl F)))).1 i a =
      if ha : a.1 < k then if hi : i.1 < N then F.1 ⟨i.1, hi⟩ ⟨a.1, ha⟩ else 0
      else if a.1 = k then if i.1 = N then 1 else 0
      else if a.1 = k + 1 then if i.1 = N + 1 then 1 else 0
      else if a.1 = k + 2 then if i.1 = N + 2 then 1 else 0
      else if i.1 = N + 3 then 1 else 0 := by
  by_cases ha0 : a.1 < k
  · rw [stabilizeStiefel_apply, dif_pos (by omega), dif_pos ha0]
    by_cases hi3 : i.1 < N + 3
    · rw [dif_pos hi3, stabilizeStiefel_apply, dif_pos (by dsimp; omega)]
      by_cases hi2 : i.1 < N + 2
      · rw [dif_pos hi2, stabilizeStiefel_apply, dif_pos (by dsimp; omega)]
        by_cases hi1 : i.1 < N + 1
        · rw [dif_pos hi1, stabilizeStiefel_apply, dif_pos (by dsimp; omega)]
        · rw [dif_neg hi1, dif_neg (by omega)]
      · rw [dif_neg hi2, dif_neg (by omega)]
    · rw [dif_neg hi3, dif_neg (by omega)]
  · rw [dif_neg ha0]
    by_cases hak : a.1 = k
    · rw [if_pos hak, stabilizeStiefel_apply, dif_pos (by omega)]
      by_cases hi3 : i.1 < N + 3
      · rw [dif_pos hi3, stabilizeStiefel_apply, dif_pos (by dsimp; omega)]
        by_cases hi2 : i.1 < N + 2
        · rw [dif_pos hi2, stabilizeStiefel_apply, dif_pos (by dsimp; omega)]
          by_cases hi1 : i.1 < N + 1
          · rw [dif_pos hi1, stabilizeStiefel_apply, dif_neg (by dsimp; omega)]
          · rw [dif_neg hi1, if_neg (by omega)]
        · rw [dif_neg hi2, if_neg (by omega)]
      · rw [dif_neg hi3, if_neg (by omega)]
    · rw [if_neg hak]
      by_cases hak1 : a.1 = k + 1
      · rw [if_pos hak1, stabilizeStiefel_apply, dif_pos (by omega)]
        by_cases hi3 : i.1 < N + 3
        · rw [dif_pos hi3, stabilizeStiefel_apply, dif_pos (by dsimp; omega)]
          by_cases hi2 : i.1 < N + 2
          · rw [dif_pos hi2, stabilizeStiefel_apply, dif_neg (by dsimp; omega)]
          · rw [dif_neg hi2, if_neg (by omega)]
        · rw [dif_neg hi3, if_neg (by omega)]
      · rw [if_neg hak1]
        by_cases hak2 : a.1 = k + 2
        · rw [if_pos hak2, stabilizeStiefel_apply, dif_pos (by omega)]
          by_cases hi3 : i.1 < N + 3
          · rw [dif_pos hi3, stabilizeStiefel_apply, dif_neg (by dsimp; omega)]
          · rw [dif_neg hi3, if_neg (by omega)]
        · rw [if_neg hak2, stabilizeStiefel_apply, dif_neg (by omega)]

lemma quatAlignRot_blockStiefel (k N k0 : ℕ) (F : Stiefel k N) :
    stiefelLeftMul (quatAlignRot N k0) (blockStiefel F (quatFrame k0 (quatSphereBasepoint k0))) =
      stabilizeStiefel (by omega : N + 3 + 1 ≤ N + 4 * (k0 + 1))
        (stabilizeStiefel le_rfl (stabilizeStiefel le_rfl (stabilizeStiefel le_rfl F))) := by
  apply Subtype.ext; ext i a
  change ((quatAlignRot N k0).1 *ᵥ (fun r => (blockStiefel F (quatFrame k0 (quatSphereBasepoint k0))).1 r a)) i = _
  rw [stabilizeStiefel4_apply]
  refine Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) a
  · let col : EuclideanSpace ℝ (Fin N) := (EuclideanSpace.equiv (Fin N) ℝ).symm fun j => F.1 j a₁
    have hv := congrArg (fun u : EuclideanSpace ℝ (Fin (N + 4 * (k0 + 1))) => u i) (quatAlignRot_mulVec_add N k0 col 0)
    have hLHS : ((quatAlignRot N k0).1 *ᵥ (fun r => (blockStiefel F (quatFrame k0 (quatSphereBasepoint k0))).1 r (Fin.castAdd 4 a₁))) i =
        (soActVec (quatAlignRot N k0) ((EuclideanSpace.equiv _ ℝ).symm (Fin.addCases (fun j => col j)
          (fun j => quatToRealEquiv (k0 + 1) (quatRightMul (quatSphereBasepoint k0).1 0) j)))) i := by
      change ((quatAlignRot N k0).1 *ᵥ _) i = ((quatAlignRot N k0).1 *ᵥ _) i; congr 2; funext r
      refine Fin.addCases (fun r₁ => by simp [blockStiefel, col]) (fun r₂ => by
        have : quatRightMul (quatSphereBasepoint k0).1 (0 : ℍ) = 0 := PiLp.ext fun _ => mul_zero _
        simp [blockStiefel, this]) r
    rw [hLHS, hv, snocPad4_apply, dif_pos (show (Fin.castAdd 4 a₁).1 < k from a₁.2)]
    by_cases hi0 : i.1 < N <;> simp [hi0, col, map_zero]
  · let c_a : ℍ := Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 (Pi.single (M := fun _ : Fin 4 => ℝ) a₂ 1))
    have hv := congrArg (fun u : EuclideanSpace ℝ (Fin (N + 4 * (k0 + 1))) => u i) (quatAlignRot_mulVec_add N k0 0 c_a)
    have hLHS : ((quatAlignRot N k0).1 *ᵥ (fun r => (blockStiefel F (quatFrame k0 (quatSphereBasepoint k0))).1 r (Fin.natAdd k a₂))) i =
        (soActVec (quatAlignRot N k0) ((EuclideanSpace.equiv _ ℝ).symm (Fin.addCases (fun j => (0 : EuclideanSpace ℝ (Fin N)) j)
          (fun j => quatToRealEquiv (k0 + 1) (quatRightMul (quatSphereBasepoint k0).1 c_a) j)))) i := by
      change ((quatAlignRot N k0).1 *ᵥ _) i = ((quatAlignRot N k0).1 *ᵥ _) i; congr 2; funext r
      refine Fin.addCases (fun r₁ => by simp [blockStiefel]) (fun r₂ => by simp [blockStiefel, quatFrame]; rfl) r
    rw [hLHS, hv, snocPad4_apply]
    have hca : ∀ b : Fin 4, Quaternion.linearIsometryEquivTuple c_a b = if b.1 = a₂.1 then 1 else 0 := fun b => by
      change (Quaternion.linearIsometryEquivTuple (Quaternion.linearIsometryEquivTuple.symm _)) b = _
      rw [LinearIsometryEquiv.apply_symm_apply]
      change Pi.single (M := fun _ : Fin 4 => ℝ) a₂ 1 b = _
      simp [Pi.single_apply, Fin.ext_iff]
    rw [hca 0, hca 1, hca 2, hca 3]
    have hval : (Fin.natAdd k a₂).1 = k + a₂.1 := Fin.val_natAdd k a₂
    simp only [hval, show ¬ (k + a₂.1 < k) by omega, ↓reduceDIte]
    fin_cases a₂
    · simp only [Fin.val_zero, Nat.add_zero, ↓reduceIte, show (1 : Fin 4).1 ≠ 0 by decide,
        show (2 : Fin 4).1 ≠ 0 by decide, show (3 : Fin 4).1 ≠ 0 by decide]
      by_cases hi : i.1 < N
      · rw [dif_pos hi, if_neg (by omega)]; rfl
      · rw [dif_neg hi]; by_cases h0 : i.1 = N <;> simp [h0]
    · simp only [Fin.val_one, show k + 1 ≠ k by omega, ↓reduceIte,
        show (0 : Fin 4).1 ≠ 1 by decide, show (2 : Fin 4).1 ≠ 1 by decide, show (3 : Fin 4).1 ≠ 1 by decide]
      by_cases hi : i.1 < N
      · rw [dif_pos hi, if_neg (by omega)]; rfl
      · rw [dif_neg hi]; by_cases h0 : i.1 = N
        · rw [if_pos h0, if_neg (by omega)]
        · rw [if_neg h0]; by_cases h1 : i.1 = N + 1 <;> simp [h1]
    · simp only [Fin.val_two, show k + 2 ≠ k by omega, show k + 2 ≠ k + 1 by omega, ↓reduceIte,
        show (0 : Fin 4).1 ≠ 2 by decide, show (1 : Fin 4).1 ≠ 2 by decide, show (3 : Fin 4).1 ≠ 2 by decide]
      by_cases hi : i.1 < N
      · rw [dif_pos hi, if_neg (by omega)]; rfl
      · rw [dif_neg hi]; by_cases h0 : i.1 = N
        · rw [if_pos h0, if_neg (by omega)]
        · rw [if_neg h0]; by_cases h1 : i.1 = N + 1
          · rw [if_pos h1, if_neg (by omega)]
          · rw [if_neg h1]; by_cases h2 : i.1 = N + 2 <;> simp [h2]
    · simp only [show (3 : Fin 4).1 = 3 from rfl, show k + 3 ≠ k by omega, show k + 3 ≠ k + 1 by omega,
        show k + 3 ≠ k + 2 by omega, ↓reduceIte,
        show (0 : Fin 4).1 ≠ 3 by decide, show (1 : Fin 4).1 ≠ 3 by decide, show (2 : Fin 4).1 ≠ 3 by decide]
      by_cases hi : i.1 < N
      · rw [dif_pos hi, if_neg (by omega)]; rfl
      · rw [dif_neg hi]; by_cases h0 : i.1 = N
        · rw [if_pos h0, if_neg (by omega)]
        · rw [if_neg h0]; by_cases h1 : i.1 = N + 1
          · rw [if_pos h1, if_neg (by omega)]
          · rw [if_neg h1]; by_cases h2 : i.1 = N + 2
            · rw [if_pos h2, if_neg (by omega)]
            · rw [if_neg h2]

private lemma spinorStepEmbed_apply {k m m' : ℕ} (h : m ≤ m') (v : RealSpinorSphere k (m + 1))
    (j : Fin (m' + 1)) (S : Finset (Fin (k + 1))) :
    (spinorStepEmbed h v).1 (j, S) =
      if hj : j.1 < m + 1 then
        if Fin.last k ∉ S then v.1 (⟨j.1, hj⟩, S.preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h)) else 0
      else 0 := by
  change (if hj : j.1 < m + 1 then (if Fin.last k ∉ S then _ else 0) else 0) = _
  split_ifs <;> rfl

lemma spinorTensorUnit_vac4_eq_four_step (k m : ℕ) (v : RealSpinorSphere k (m + 1)) :
    spinorTensorUnit k m (vacSpinor 4) (by
      have hsq : ‖vacSpinor 4‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (∅ : Finset (Fin 4))
          (fun _ _ hS => by simp [vacSpinor, hS]) (fun h => absurd (Finset.mem_univ _) h)]; simp [vacSpinor]
      nlinarith [norm_nonneg (vacSpinor 4)]) v =
    spinorStepEmbed (le_refl m) (spinorStepEmbed (le_refl m) (spinorStepEmbed (le_refl m) (spinorStepEmbed (le_refl m) v))) := by
  apply Subtype.ext; apply PiLp.ext; rintro ⟨j, S⟩
  change v.1 (j, S.preimage (Fin.castAddEmb 4) _) * vacSpinor 4 (S.preimage (Fin.natAddEmb k) _) = _
  rw [spinorStepEmbed_apply, dif_pos j.2]
  have hiff : S.preimage (Fin.natAddEmb k) (fun _ _ _ _ h => (Fin.natAddEmb k).injective h) = ∅ ↔
      (Fin.last (k + 3) ∉ S ∧ Fin.last (k + 2) ∉ S.preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h) ∧
        Fin.last (k + 1) ∉ (S.preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h)).preimage
          Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h) ∧
        Fin.last k ∉ ((S.preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h)).preimage
          Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h)).preimage
          Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h)) := by
    have he3 : Fin.natAddEmb k (3 : Fin 4) = Fin.last (k + 3) := Fin.ext rfl
    have he2 : Fin.natAddEmb k (2 : Fin 4) = Fin.castSuccEmb (Fin.last (k + 2)) := Fin.ext rfl
    have he1 : Fin.natAddEmb k (1 : Fin 4) = Fin.castSuccEmb (Fin.castSuccEmb (Fin.last (k + 1))) := Fin.ext rfl
    have he0 : Fin.natAddEmb k (0 : Fin 4) = Fin.castSuccEmb (Fin.castSuccEmb (Fin.castSuccEmb (Fin.last k))) := Fin.ext (Nat.add_zero k)
    rw [Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h
      refine ⟨fun hm => h 3 (Finset.mem_preimage.mpr (he3.symm ▸ hm)),
        fun hm => h 2 (Finset.mem_preimage.mpr (he2.symm ▸ Finset.mem_preimage.mp hm)),
        fun hm => h 1 (Finset.mem_preimage.mpr (he1.symm ▸ Finset.mem_preimage.mp (Finset.mem_preimage.mp hm))),
        fun hm => h 0 (Finset.mem_preimage.mpr (he0.symm ▸ Finset.mem_preimage.mp (Finset.mem_preimage.mp (Finset.mem_preimage.mp hm))))⟩
    · rintro ⟨h3, h2, h1, h0⟩ a hm
      have hma : Fin.natAddEmb k a ∈ S := Finset.mem_preimage.mp hm
      fin_cases a
      · exact h0 (Finset.mem_preimage.mpr (Finset.mem_preimage.mpr (Finset.mem_preimage.mpr (he0 ▸ hma))))
      · exact h1 (Finset.mem_preimage.mpr (Finset.mem_preimage.mpr (he1 ▸ hma)))
      · exact h2 (Finset.mem_preimage.mpr (he2 ▸ hma))
      · exact h3 (he3 ▸ hma)
  by_cases hE : S.preimage (Fin.natAddEmb k) (fun _ _ _ _ h => (Fin.natAddEmb k).injective h) = ∅
  · obtain ⟨h3, h2, h1, h0⟩ := hiff.mp hE
    rw [hE, show vacSpinor 4 ∅ = 1 by simp [vacSpinor], mul_one, if_pos h3,
      spinorStepEmbed_apply, dif_pos j.2, if_pos h2,
      spinorStepEmbed_apply, dif_pos j.2, if_pos h1,
      spinorStepEmbed_apply, dif_pos j.2, if_pos h0]
    have hca : ∀ a : Fin k, Fin.castAddEmb 4 a =
        Fin.castSuccEmb (Fin.castSuccEmb (Fin.castSuccEmb (Fin.castSuccEmb a))) := fun _ => Fin.ext rfl
    have hS : S.preimage (Fin.castAddEmb 4) (fun _ _ _ _ h => (Fin.castAddEmb 4).injective h) =
        (((S.preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h)).preimage
          Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h)).preimage
          Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h)).preimage
          Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h) :=
      Finset.ext fun a =>
        ⟨fun hm => Finset.mem_preimage.mpr (Finset.mem_preimage.mpr (Finset.mem_preimage.mpr (Finset.mem_preimage.mpr (hca a ▸ Finset.mem_preimage.mp hm)))),
         fun hm => Finset.mem_preimage.mpr ((hca a).symm ▸ Finset.mem_preimage.mp (Finset.mem_preimage.mp (Finset.mem_preimage.mp (Finset.mem_preimage.mp hm))))⟩
    exact congrArg (fun p => v.1 p) (Prod.ext (Fin.ext rfl) hS)
  · rw [show vacSpinor 4 _ = 0 by simp [vacSpinor, hE], mul_zero]
    by_cases h3 : Fin.last (k + 3) ∉ S
    · rw [if_pos h3, spinorStepEmbed_apply, dif_pos j.2]
      by_cases h2 : Fin.last (k + 2) ∉ S.preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h)
      · rw [if_pos h2, spinorStepEmbed_apply, dif_pos j.2]
        by_cases h1 : Fin.last (k + 1) ∉ (S.preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h)).preimage
            Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h)
        · rw [if_pos h1, spinorStepEmbed_apply, dif_pos j.2, if_neg (fun h0 => hE (hiff.mpr ⟨h3, h2, h1, h0⟩))]
        · rw [if_neg h1]
      · rw [if_neg h2]
    · rw [if_neg h3]

lemma snocPad_norm_sq {M M' : ℕ} (h : M + 1 ≤ M') (v : EuclideanSpace ℝ (Fin M)) (r : ℝ) :
    ‖snocPad h v r‖ ^ 2 = ‖v‖ ^ 2 + r ^ 2 := by
  rw [snocPad, norm_padEuclid, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]; simp [Fin.snoc]

private abbrev SpinPrin (k N m : ℕ) :=
  PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m + 1)) N

def wittenMidBaseRaw (k N m k0 : ℕ) (p : I × SpinPrin k N m) :
    (spinStructure (k + 4) (N + 4 * (k0 + 1)) m).B :=
  Quotient.mk _ (PrincipalTotal.mk
    (stiefelLeftMul (quatAlignRot N k0) (blockStiefel p.2.frame (quatFrame k0 (quatSphereBasepoint k0))))
    (spinorTensorUnit k m (wittenSpinor4Path p.1) (norm_wittenSpinor4Path p.1) p.2.fiber))

lemma wittenMidBaseRaw_resp (k N m k0 : ℕ) (τ : I) (q₁ q₂ : SpinPrin k N m)
    (h : (MulAction.orbitRel (SpinGroup k) (SpinPrin k N m)).r q₁ q₂) :
    wittenMidBaseRaw k N m k0 (τ, q₁) = wittenMidBaseRaw k N m k0 (τ, q₂) := by
  rcases h with ⟨g, hg⟩; refine Quotient.sound ⟨spinEmbed (Fin.castAddEmb 4) g, ?_⟩
  dsimp only at hg ⊢; rw [← hg]; apply principalTotalEquivProd.injective; refine Prod.ext ?_ ?_
  · change soToOrthogonal (k + 4) (spinToSO (k + 4) (spinEmbed (Fin.castAddEmb 4) g)) •
        stiefelLeftMul (quatAlignRot N k0) (blockStiefel q₂.frame (quatFrame k0 (quatSphereBasepoint k0))) =
      stiefelLeftMul (quatAlignRot N k0) (blockStiefel (soToOrthogonal k (spinToSO k g) • q₂.frame) (quatFrame k0 (quatSphereBasepoint k0)))
    rw [← stiefelLeftMul_comm_orthogonal]; congr 1
    simpa [map_one, one_smul] using (blockStiefel_smul g 1 q₂.frame (quatFrame k0 (quatSphereBasepoint k0))).symm
  · exact (spinorTensorUnit_smul_left k m _ _ g q₂.fiber).symm

lemma continuous_wittenMidBaseRaw (k N m k0 : ℕ) : Continuous (wittenMidBaseRaw k N m k0) := by
  have hblk : Continuous (fun p : I × SpinPrin k N m => blockStiefel p.2.frame (quatFrame k0 (quatSphereBasepoint k0))) :=
    Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun a => by
      refine Fin.addCases (fun i₁ => Fin.addCases (fun a₁ => ?_) (fun _ => ?_) a)
        (fun i₂ => Fin.addCases (fun _ => ?_) (fun a₂ => ?_) a) i
      · exact ((continuous_apply a₁).comp ((continuous_apply i₁).comp
          ((continuous_subtype_val : Continuous fun F : Stiefel k N => F.1).comp
            (continuous_fst.comp (principalTotalHomeoProd.continuous.comp continuous_snd))))).congr fun _ => by simp; rfl
      · exact (continuous_const (y := (0 : ℝ))).congr fun _ => by simp
      · exact (continuous_const (y := (0 : ℝ))).congr fun _ => by simp
      · exact (continuous_const (y := (quatFrame k0 (quatSphereBasepoint k0)).1 i₂ a₂)).congr fun _ => by simp) _
  have hsp : Continuous (fun p : I × SpinPrin k N m =>
      spinorTensorUnit k m (wittenSpinor4Path p.1) (norm_wittenSpinor4Path p.1) p.2.fiber) :=
    Continuous.subtype_mk ((EuclideanSpace.equiv _ ℝ).symm.continuous.comp <| continuous_pi fun ⟨j, S⟩ =>
      ((EuclideanSpace.proj (j, S.preimage (Fin.castAddEmb 4) _)).continuous.comp
        (continuous_subtype_val.comp (continuous_snd.comp (principalTotalHomeoProd.continuous.comp continuous_snd)))).mul
      ((EuclideanSpace.proj (S.preimage (Fin.natAddEmb k) _)).continuous.comp
        (continuous_wittenSpinor4Path.comp continuous_fst))) _
  exact continuous_quotient_mk'.comp <| principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
    ((continuous_stiefelLeftMul (k := k + 4) (N := N + 4 * (k0 + 1))).comp (continuous_const.prodMk hblk)).prodMk hsp

/-- Aligned classifying-space homotopy `I × BSpin(k, N, m) → BSpin(k + 4, N + 4(k0 + 1), m)`. -/
def wittenMidBase (k N m k0 : ℕ) :
    C(I × (spinStructure k N m).B, (spinStructure (k + 4) (N + 4 * (k0 + 1)) m).B) where
  toFun p := Quotient.liftOn p.2 (fun q => wittenMidBaseRaw k N m k0 (p.1, q)) (wittenMidBaseRaw_resp k N m k0 p.1)
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_lift_prod_right (continuous_wittenMidBaseRaw k N m k0)

def wittenMidRawVec {N k0 : ℕ} (v : EuclideanSpace ℝ (Fin N)) (c : ℍ) :
    EuclideanSpace ℝ (Fin (N + 4 * (k0 + 1))) :=
  (EuclideanSpace.equiv (Fin (N + 4 * (k0 + 1))) ℝ).symm
    (Fin.addCases (fun i => v i) (fun j => quatToRealEquiv (k0 + 1) (quatRightMul (quatSphereBasepoint k0).1 c) j))

lemma wittenMidRawVec_left {N k0 : ℕ} (v : EuclideanSpace ℝ (Fin N)) (c : ℍ) (i : Fin N) :
    wittenMidRawVec (k0 := k0) v c (Fin.castAdd (4 * (k0 + 1)) i) = v i := by
  change Fin.addCases (motive := fun _ => ℝ) (fun i => v i)
    (fun j => quatToRealEquiv (k0 + 1) (quatRightMul (quatSphereBasepoint k0).1 c) j) (Fin.castAdd _ i) = _
  exact Fin.addCases_left i

lemma wittenMidRawVec_right {N k0 : ℕ} (v : EuclideanSpace ℝ (Fin N)) (c : ℍ) (j : Fin (4 * (k0 + 1))) :
    wittenMidRawVec (k0 := k0) v c (Fin.natAdd N j) = quatToRealEquiv (k0 + 1) (quatRightMul (quatSphereBasepoint k0).1 c) j := by
  change Fin.addCases (motive := fun _ => ℝ) (fun i => v i)
    (fun j => quatToRealEquiv (k0 + 1) (quatRightMul (quatSphereBasepoint k0).1 c) j) (Fin.natAdd _ j) = _
  exact Fin.addCases_right j

lemma norm_wittenMidRawVec {N k0 : ℕ} (v : EuclideanSpace ℝ (Fin N)) (c : ℍ) :
    ‖wittenMidRawVec (k0 := k0) v c‖ = Real.sqrt (‖v‖ ^ 2 + ‖c‖ ^ 2) := by
  have hw : ‖quatToRealEquiv (k0 + 1) (quatRightMul (quatSphereBasepoint k0).1 c)‖ = ‖c‖ := by
    rw [(quatToRealEquiv (k0 + 1)).norm_map, norm_quatRightMul, norm_eq_of_mem_sphere (quatSphereBasepoint k0), one_mul]
  have hsq : ‖wittenMidRawVec (k0 := k0) v c‖ ^ 2 = ‖v‖ ^ 2 + ‖c‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
    simp_rw [wittenMidRawVec_left, wittenMidRawVec_right, ← EuclideanSpace.norm_sq_eq, hw]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

def wittenTPre (k : ℕ) (st : I × (Fin (1 + (k + 4)) → I)) (i : Fin (1 + k)) : I :=
  if i.1 = 0 then Set.projIcc 0 1 zero_le_one ((2 - st.1.1) * (st.2 (0 : Fin (1 + (k + 4)))).1) else st.2 ⟨i.1, by omega⟩

lemma continuous_wittenTPre (k : ℕ) : Continuous (wittenTPre k) := continuous_pi fun i => by
  by_cases hi : i.1 = 0
  · refine (continuous_projIcc.comp ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp ((continuous_apply (0 : Fin (1 + (k + 4)))).comp continuous_snd)))).congr fun _ => (if_pos hi).symm
  · exact ((continuous_apply (⟨i.1, by omega⟩ : Fin (1 + (k + 4)))).comp continuous_snd).congr fun _ => (if_neg hi).symm

def wittenTSuf (k : ℕ) (t : Fin (1 + (k + 4)) → I) (j : Fin 4) : I := t ⟨1 + k + j.1, by omega⟩

/-- Concrete sanity check: `quatAlignRotPath 6 1` starts at `1`, and `quatAlignRot 6 1` maps the
pure `imI`-coordinate `(0, z₀ · i)` to the standard slot `e_7`. -/
theorem quatAlignRot_sanity :
    quatAlignRotPath 6 1 0 = 1 ∧
    soActVec (quatAlignRot 6 1)
      ((EuclideanSpace.equiv (Fin (6 + 4 * (1 + 1))) ℝ).symm
        (Fin.addCases (fun _ : Fin 6 => (0 : ℝ))
          (fun j : Fin (4 * (1 + 1)) => quatToRealEquiv 2 (quatRightMul (quatSphereBasepoint 1).1 (⟨0, 1, 0, 0⟩ : ℍ)) j)))
      ⟨7, by omega⟩ = 1 := by
  refine ⟨quatAlignRotPath_zero 6 1, ?_⟩
  have h := congrArg (fun u : EuclideanSpace ℝ (Fin (6 + 4 * (1 + 1))) => u ⟨7, by omega⟩)
    (quatAlignRot_mulVec_add 6 1 0 (⟨0, 1, 0, 0⟩ : ℍ))
  rw [snocPad4_apply] at h; exact h.trans rfl

end SymmetryPhysics.Topology.GeometricBordism.WittenSU2
