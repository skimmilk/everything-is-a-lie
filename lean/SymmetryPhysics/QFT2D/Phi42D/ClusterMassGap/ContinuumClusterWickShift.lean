/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterGreenBounds

/-!
# Uniform-in-`δ` Single-Square Dirichlet Boundary Deficit `L⁴` and `L²` Bounds

Bounds the lattice Dirichlet Wick shift `latticeWickShift δ m Λ x = G_{δ,ℝ²}(0) - G_{δ,Λ}(x, x)`
integrated over a unit square `Δ` (`M × M` sites at spacing `δ = 1 / M`) uniformly in `δ`, `Λ ⊇ Δ`,
and `m ≥ 1` (`m * δ ≤ 1`):

1. `singleSquare_wickShift_l4_le`:
   `δ² * ∑ x ∈ unitSquareSites M Δ, (latticeWickShift δ m Λ x)⁴ ≤ wickShiftL4Const / m`.
2. `singleSquare_wickShift_l2_le`:
   `δ² * ∑ x ∈ unitSquareSites M Δ, (latticeWickShift δ m Λ x)² ≤ wickShiftL2Const / √m`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter Set Topology

noncomputable section

/-- Explicit constants for the uniform-in-`δ` single-square boundary deficit `L⁴` and `L²` bounds. -/
def wickShiftL4Const : ℝ := 8 * (9 * freeGreenLogConst 1) ^ 4 + 16 * freeGreenExpConst ^ 4
def wickShiftL2Const : ℝ := Real.sqrt wickShiftL4Const

theorem wickShiftL4Const_pos : 0 < wickShiftL4Const := by
  unfold wickShiftL4Const; have := freeGreenLogConst_pos 1; have := freeGreenExpConst_pos; positivity

theorem wickShiftL2Const_pos : 0 < wickShiftL2Const :=
  Real.sqrt_pos.mpr wickShiftL4Const_pos

/-- **Single-Square Boundary Deficit `L⁴_δ` Bound:**
for `1 ≤ M`, `δ = (M : ℝ)⁻¹`, `1 ≤ m` with `m * δ ≤ 1`, unit square `Δ`, and ANY finite site set
`Λ` containing `unitSquareSites M Δ`,
`δ² * ∑ x ∈ unitSquareSites M Δ, (latticeWickShift δ m Λ x)⁴ ≤ wickShiftL4Const / m`. -/
theorem singleSquare_wickShift_l4_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Δ : ℤ × ℤ) {Λ : Finset (ℤ × ℤ)} (hsub : unitSquareSites M Δ ⊆ Λ) :
    let δ : ℝ := (M : ℝ)⁻¹
    δ ^ 2 * ∑ x ∈ unitSquareSites M Δ, (latticeWickShift δ m Λ x) ^ 4 ≤ wickShiftL4Const / m := by
  intro δ
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hδ : 0 < δ := inv_pos.mpr hMpos
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  let stepDist : ℤ × ℤ → ℕ := fun x =>
    min (min ((x.1 - Δ.1 * (M : ℤ)).toNat + 1) (((Δ.1 + 1) * (M : ℤ) - x.1).toNat))
        (min ((x.2 - Δ.2 * (M : ℤ)).toNat + 1) (((Δ.2 + 1) * (M : ℤ) - x.2).toNat))
  have hbd_step : ∀ x ∈ unitSquareSites M Δ, 1 ≤ stepDist x ∧ stepDist x ≤ M ∧
      ∀ z ∈ latticeBoundary (unitSquareSites M Δ), stepDist x ≤ linfNorm (z - x) := fun x hx => by
    simp only [unitSquareSites, Finset.mem_product, Finset.mem_Ico] at hx
    have h1 : (Δ.1 + 1) * (M : ℤ) = Δ.1 * (M : ℤ) + (M : ℤ) := by ring
    have h2 : (Δ.2 + 1) * (M : ℤ) = Δ.2 * (M : ℤ) + (M : ℤ) := by ring
    refine ⟨by dsimp only [stepDist]; omega, by dsimp only [stepDist]; omega, fun z hz => ?_⟩
    have hz_out := (mem_latticeBoundary_iff.mp hz).1
    simp only [unitSquareSites, Finset.mem_product, Finset.mem_Ico, not_and_or, not_le, not_lt] at hz_out
    dsimp only [stepDist, linfNorm, Prod.fst_sub, Prod.snd_sub]
    rcases hz_out with (h1 | h1) | (h2 | h2) <;> omega
  have hpt_le : ∀ x ∈ unitSquareSites M Δ,
      (latticeWickShift δ m Λ x) ^ 4 ≤
        (if m * (δ * (stepDist x : ℝ)) ≤ 1 then
          (9 * freeGreenLogConst 1) ^ 4 * (m * (δ * (stepDist x : ℝ))) ^ (-(1 : ℝ) / 2)
        else
          freeGreenExpConst ^ 4 * Real.exp (-(m / 2) * (δ * (stepDist x : ℝ)))) := fun x hx => by
    have hmono : latticeWickShift δ m Λ x ≤ latticeWickShift δ m (unitSquareSites M Δ) x := by
      unfold latticeWickShift
      linarith [latticeDirichletGreen_mono hδ hm hsub x x]
    have hnn := latticeWickShift_nonneg hδ hm Λ x
    obtain ⟨hs1, _, hsep⟩ := hbd_step x hx
    have hmd_pos : 0 < m * (δ * (stepDist x : ℝ)) := mul_pos hm (mul_pos hδ (Nat.cast_pos.mpr hs1))
    have hbd_shift : ∀ (B : ℝ), 0 ≤ B → (∀ z ∈ latticeBoundary (unitSquareSites M Δ), freeLatticeGreen δ m (z - x) ≤ B) →
        latticeWickShift δ m (unitSquareSites M Δ) x ≤ B := fun B hB hB_bd =>
      latticeWickShift_le_of_boundary hδ hm (unitSquareSites M Δ) hx hB hB_bd
    split_ifs with hnear
    · have h1r : (1 : ℝ) ≤ (m * (δ * (stepDist x : ℝ))) ^ (-(1 : ℝ) / 8) := by
        rw [show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring, Real.rpow_neg hmd_pos.le,
          one_le_inv₀ (Real.rpow_pos_of_pos hmd_pos _)]
        exact Real.rpow_le_one hmd_pos.le hnear (by norm_num)
      have hG : latticeWickShift δ m (unitSquareSites M Δ) x ≤
          9 * freeGreenLogConst 1 * (m * (δ * (stepDist x : ℝ))) ^ (-(1 : ℝ) / 8) := by
        refine hbd_shift _ (by have := freeGreenLogConst_pos 1; positivity) fun z hz => ?_
        have hzx_ge : stepDist x ≤ linfNorm (z - x) := hsep z hz
        have hne : z - x ≠ 0 := fun h0 => by rw [h0] at hzx_ge; simp [linfNorm] at hzx_ge; omega
        rw [freeLatticeGreen_scale hδ hm (z - x)]
        have hnorm_ge : m * (δ * (stepDist x : ℝ)) ≤ euclidNorm2D (latticeScale (m * δ) (z - x)) := by
          unfold euclidNorm2D latticeScale; refine Real.le_sqrt_of_sq_le ?_
          have hlinf_r : (stepDist x : ℝ) ≤ max |((z - x).1 : ℝ)| |((z - x).2 : ℝ)| := by
            have h1 : |((z - x).1 : ℝ)| = ((z - x).1.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            have h2 : |((z - x).2 : ℝ)| = ((z - x).2.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rw [h1, h2, ← Nat.cast_max]; exact_mod_cast hzx_ge
          rcases le_total |((z - x).2 : ℝ)| |((z - x).1 : ℝ)| with h | h
          · rw [max_eq_left h] at hlinf_r
            have h1 : m * (δ * (stepDist x : ℝ)) ≤ (m * δ) * |((z - x).1 : ℝ)| := by nlinarith [mul_pos hm hδ]
            have hsq := pow_le_pow_left₀ hmd_pos.le h1 2
            rw [mul_pow (m * δ), sq_abs] at hsq; dsimp only; linarith [sq_nonneg (m * δ * ((z - x).2 : ℝ))]
          · rw [max_eq_right h] at hlinf_r
            have h2 : m * (δ * (stepDist x : ℝ)) ≤ (m * δ) * |((z - x).2 : ℝ)| := by nlinarith [mul_pos hm hδ]
            have hsq := pow_le_pow_left₀ hmd_pos.le h2 2
            rw [mul_pow (m * δ), sq_abs] at hsq; dsimp only; linarith [sq_nonneg (m * δ * ((z - x).1 : ℝ))]
        have hlog := freeLatticeGreen_le_log (mul_pos hm hδ) zero_lt_one hne
        have hm1' : max 0 (-Real.log (euclidNorm2D (latticeScale (m * δ) (z - x)))) ≤
            max 0 (-Real.log (m * (δ * (stepDist x : ℝ)))) :=
          max_le_max_left 0 (neg_le_neg (Real.log_le_log hmd_pos hnorm_ge))
        have hm2 := max_zero_neg_log_le_rpow hmd_pos
        nlinarith [freeGreenLogConst_pos 1]
      have h4 := pow_le_pow_left₀ hnn (hmono.trans hG) 4
      rw [mul_pow, ← Real.rpow_natCast ((m * (δ * (stepDist x : ℝ))) ^ _), ← Real.rpow_mul hmd_pos.le] at h4
      simpa only [show -(1 : ℝ) / 8 * (4 : ℕ) = -(1 : ℝ) / 2 by norm_num] using h4
    · push Not at hnear
      have hG : latticeWickShift δ m (unitSquareSites M Δ) x ≤
          freeGreenExpConst * Real.exp (-(m / 8) * (δ * (stepDist x : ℝ))) := by
        refine hbd_shift _ (by have := freeGreenExpConst_pos; positivity) fun z hz => ?_
        have hzx_ge : stepDist x ≤ linfNorm (z - x) := hsep z hz
        have hne : z - x ≠ 0 := fun h0 => by rw [h0] at hzx_ge; simp [linfNorm] at hzx_ge; omega
        have hmax_ge : δ * (stepDist x : ℝ) ≤ max |δ * ((z - x).1 : ℝ)| |δ * ((z - x).2 : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_pos hδ, ← mul_max_of_nonneg _ _ hδ.le]
          refine mul_le_mul_of_nonneg_left ?_ hδ.le
          have h1 : |((z - x).1 : ℝ)| = ((z - x).1.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have h2 : |((z - x).2 : ℝ)| = ((z - x).2.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [h1, h2, ← Nat.cast_max]; exact_mod_cast hzx_ge
        have hl1_ge : (stepDist x : ℝ) ≤ |((z - x).1 : ℝ)| + |((z - x).2 : ℝ)| := by
          have h1 : |((z - x).1 : ℝ)| = ((z - x).1.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have h2 : |((z - x).2 : ℝ)| = ((z - x).2.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [h1, h2, ← Nat.cast_add]
          exact_mod_cast (by unfold linfNorm at hzx_ge; omega : stepDist x ≤ (z - x).1.natAbs + (z - x).2.natAbs)
        exact (freeLatticeGreen_exp_le hδ hm hmδ hne).trans
          (mul_le_mul (div_le_self freeGreenExpConst_pos.le (by nlinarith))
            (Real.exp_le_exp.mpr (by nlinarith [mul_pos hm hδ])) (Real.exp_pos _).le freeGreenExpConst_pos.le)
      have h4 := pow_le_pow_left₀ hnn (hmono.trans hG) 4
      rw [mul_pow, ← Real.exp_nat_mul] at h4
      exact h4.trans_eq (by congr 2; push_cast; ring)
  have hlayer_card : ∀ k : ℕ, ((unitSquareSites M Δ).filter fun x => stepDist x = k).card ≤ 4 * M := fun k => by
    let I1 := Finset.Ico (Δ.1 * (M : ℤ)) ((Δ.1 + 1) * (M : ℤ))
    let I2 := Finset.Ico (Δ.2 * (M : ℤ)) ((Δ.2 + 1) * (M : ℤ))
    let E1 := I2.image (fun y => (Δ.1 * (M : ℤ) + (k : ℤ) - 1, y))
    let E2 := I2.image (fun y => ((Δ.1 + 1) * (M : ℤ) - (k : ℤ), y))
    let E3 := I1.image (fun x => (x, Δ.2 * (M : ℤ) + (k : ℤ) - 1))
    let E4 := I1.image (fun x => (x, (Δ.2 + 1) * (M : ℤ) - (k : ℤ)))
    have hsubE : (unitSquareSites M Δ).filter (fun x => stepDist x = k) ⊆ ((E1 ∪ E2) ∪ E3) ∪ E4 := fun x hx => by
      rcases Finset.mem_filter.mp hx with ⟨hxΔ, hkx⟩
      have hx' := hxΔ; simp only [unitSquareSites, Finset.mem_product, Finset.mem_Ico] at hx'
      simp only [Finset.mem_union, E1, E2, E3, E4, Finset.mem_image, I1, I2, Finset.mem_Ico]
      dsimp only [stepDist] at hkx
      have hmin : (x.1 - Δ.1 * (M : ℤ)).toNat + 1 = k ∨ ((Δ.1 + 1) * (M : ℤ) - x.1).toNat = k ∨
          (x.2 - Δ.2 * (M : ℤ)).toNat + 1 = k ∨ ((Δ.2 + 1) * (M : ℤ) - x.2).toNat = k := by omega
      rcases hmin with h | h | h | h
      · left; left; left; exact ⟨x.2, hx'.2, Prod.ext (by omega) rfl⟩
      · left; left; right; exact ⟨x.2, hx'.2, Prod.ext (by omega) rfl⟩
      · left; right; exact ⟨x.1, hx'.1, Prod.ext rfl (by omega)⟩
      · right; exact ⟨x.1, hx'.1, Prod.ext rfl (by omega)⟩
    have hcI1 : I1.card = M := by simp only [I1, Int.card_Ico]; rw [show (Δ.1 + 1) * (M : ℤ) - Δ.1 * (M : ℤ) = (M : ℤ) by ring]; simp
    have hcI2 : I2.card = M := by simp only [I2, Int.card_Ico]; rw [show (Δ.2 + 1) * (M : ℤ) - Δ.2 * (M : ℤ) = (M : ℤ) by ring]; simp
    calc ((unitSquareSites M Δ).filter fun x => stepDist x = k).card
        ≤ (((E1 ∪ E2) ∪ E3) ∪ E4).card := Finset.card_le_card hsubE
      _ ≤ ((E1 ∪ E2) ∪ E3).card + E4.card := Finset.card_union_le _ _
      _ ≤ (E1 ∪ E2).card + E3.card + E4.card := by linarith [Finset.card_union_le (E1 ∪ E2) E3]
      _ ≤ E1.card + E2.card + E3.card + E4.card := by linarith [Finset.card_union_le E1 E2]
      _ ≤ I2.card + I2.card + I1.card + I1.card := by
          linarith [Finset.card_image_le (s := I2) (f := fun y => (Δ.1 * (M : ℤ) + (k : ℤ) - 1, y)),
            Finset.card_image_le (s := I2) (f := fun y => ((Δ.1 + 1) * (M : ℤ) - (k : ℤ), y)),
            Finset.card_image_le (s := I1) (f := fun x => (x, Δ.2 * (M : ℤ) + (k : ℤ) - 1)),
            Finset.card_image_le (s := I1) (f := fun x => (x, (Δ.2 + 1) * (M : ℤ) - (k : ℤ)))]
      _ = 4 * M := by rw [hcI1, hcI2]; omega
  let F : ℕ → ℝ := fun k =>
    if m * (δ * (k : ℝ)) ≤ 1 then (9 * freeGreenLogConst 1) ^ 4 * (m * (δ * (k : ℝ))) ^ (-(1 : ℝ) / 2)
    else freeGreenExpConst ^ 4 * Real.exp (-(m / 2) * (δ * (k : ℝ)))
  have hF_nn : ∀ k, 0 ≤ F k := fun k => by
    dsimp only [F]; split_ifs
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
    · exact mul_nonneg (by positivity) (Real.exp_pos _).le
  have hfib : ∑ x ∈ unitSquareSites M Δ, F (stepDist x) ≤ 4 * (M : ℝ) * ∑ k ∈ Finset.Icc 1 M, F k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := stepDist) (t := Finset.Icc 1 M)
      (fun x hx => Finset.mem_Icc.mpr ⟨(hbd_step x hx).1, (hbd_step x hx).2.1⟩)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hcongr : ∑ x ∈ (unitSquareSites M Δ).filter (fun x => stepDist x = k), F (stepDist x) =
        (((unitSquareSites M Δ).filter (fun x => stepDist x = k)).card : ℝ) * F k := by
      rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlayer_card k) (hF_nn k)
  let sN := (Finset.Icc 1 M).filter (fun k : ℕ => m * (δ * (k : ℝ)) ≤ 1)
  let sF := (Finset.Icc 1 M).filter (fun k : ℕ => ¬ m * (δ * (k : ℝ)) ≤ 1)
  have hsum_N : δ * ∑ k ∈ sN, (m * (δ * (k : ℝ))) ^ (-(1 : ℝ) / 2) ≤ 2 / m := by
    let K : ℕ := ⌊(m * δ)⁻¹⌋₊
    have hK_le : m * δ * (K : ℝ) ≤ 1 := by
      have h1 := Nat.floor_le (inv_nonneg.mpr (mul_pos hm hδ).le)
      have := mul_le_mul_of_nonneg_left h1 (mul_pos hm hδ).le
      rwa [mul_inv_cancel₀ (mul_pos hm hδ).ne'] at this
    have hsN_sub : sN ⊆ Finset.Icc 1 K := fun k hk => by
      rcases Finset.mem_filter.mp hk with ⟨hkI, hmdk⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hkI).1,
        Nat.le_floor (by rw [← one_div, le_div_iff₀ (mul_pos hm hδ)]; linarith)⟩
    have hinv_le : ∀ k ∈ Finset.Icc 1 K, ((k : ℝ)) ^ (-(1 : ℝ) / 2) ≤ 2 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) := fun k hk => by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hdiff_eq : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) * (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = 1 := by
        have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
        rw [hsub]; nlinarith [Real.mul_self_sqrt hk_pos.le, Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1)]
      have hsum_le : Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
        linarith [Real.sqrt_le_sqrt (show ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) by exact_mod_cast Nat.sub_le k 1)]
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hk_pos.le, ← Real.sqrt_eq_rpow,
        inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hk_pos)]
      nlinarith [Real.sqrt_nonneg (k : ℝ), Real.sqrt_nonneg ((k - 1 : ℕ) : ℝ)]
    have htele : ∑ k ∈ Finset.Icc 1 K, (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) = Real.sqrt (K : ℝ) := by
      induction K with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1), ih, Nat.add_sub_cancel]; ring
    calc δ * ∑ k ∈ sN, (m * (δ * (k : ℝ))) ^ (-(1 : ℝ) / 2)
        ≤ δ * ∑ k ∈ Finset.Icc 1 K, (m * (δ * (k : ℝ))) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsN_sub fun _ _ _ => Real.rpow_nonneg (by positivity) _) hδ.le
      _ = δ * (m * δ) ^ (-(1 : ℝ) / 2) * ∑ k ∈ Finset.Icc 1 K, ((k : ℝ)) ^ (-(1 : ℝ) / 2) := by
          rw [mul_assoc]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
          rw [← mul_assoc, Real.mul_rpow (mul_pos hm hδ).le hk_pos.le]
      _ ≤ δ * (m * δ) ^ (-(1 : ℝ) / 2) * (2 * Real.sqrt (K : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ k ∈ Finset.Icc 1 K, ((k : ℝ)) ^ (-(1 : ℝ) / 2)
              ≤ ∑ k ∈ Finset.Icc 1 K, 2 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) := Finset.sum_le_sum hinv_le
            _ = 2 * Real.sqrt (K : ℝ) := by rw [← Finset.mul_sum, htele]
      _ ≤ 2 / m := by
          have hsq : Real.sqrt (m * δ * (K : ℝ)) ≤ 1 := Real.sqrt_le_one.mpr hK_le
          rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (mul_pos hm hδ).le, ← Real.sqrt_eq_rpow]
          have hrt : Real.sqrt (m * δ * (K : ℝ)) = Real.sqrt (m * δ) * Real.sqrt (K : ℝ) :=
            Real.sqrt_mul (mul_pos hm hδ).le (K : ℝ)
          have hrt2 : Real.sqrt (m * δ) * Real.sqrt (m * δ) = m * δ := Real.mul_self_sqrt (mul_pos hm hδ).le
          rw [le_div_iff₀ hm]
          have hpos_rt : 0 < Real.sqrt (m * δ) := Real.sqrt_pos.mpr (mul_pos hm hδ)
          have heq : δ * (Real.sqrt (m * δ))⁻¹ * (2 * Real.sqrt (K : ℝ)) * m =
              2 * Real.sqrt (m * δ * (K : ℝ)) := by
            rw [hrt]; field_simp [hpos_rt.ne']
            rw [show δ * m = m * δ by ring, Real.sq_sqrt (mul_pos hm hδ).le]
          rw [heq]; linarith
  have hsum_F : δ * ∑ k ∈ sF, Real.exp (-(m / 2) * (δ * (k : ℝ))) ≤ 4 / m := by
    have heq : ∑ k ∈ sF, Real.exp (-(m / 2) * (δ * (k : ℝ))) = ∑ k ∈ sF, Real.exp (-(m * δ / 2) * (k : ℝ)) :=
      Finset.sum_congr rfl fun k _ => by congr 1; ring
    rw [heq]
    calc δ * ∑ k ∈ sF, Real.exp (-(m * δ / 2) * (k : ℝ))
        ≤ δ * (2 / (m * δ / 2)) :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_mul_le (by positivity) (by linarith) sF) hδ.le
      _ = 4 / m := by field_simp [hm.ne', hδ.ne']; ring
  have hsum_all : δ * ∑ k ∈ Finset.Icc 1 M, F k ≤ ((9 * freeGreenLogConst 1) ^ 4 * 2 + freeGreenExpConst ^ 4 * 4) / m := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun k => m * (δ * (k : ℝ)) ≤ 1), mul_add]
    have h1 : δ * ∑ k ∈ sN, F k ≤ (9 * freeGreenLogConst 1) ^ 4 * (2 / m) := by
      have hcongr : ∑ k ∈ sN, F k = (9 * freeGreenLogConst 1) ^ 4 * ∑ k ∈ sN, (m * (δ * (k : ℝ))) ^ (-(1 : ℝ) / 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => by simp [F, (Finset.mem_filter.mp hk).2]
      rw [hcongr, ← mul_assoc, mul_comm δ, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum_N (by positivity)
    have h2 : δ * ∑ k ∈ sF, F k ≤ freeGreenExpConst ^ 4 * (4 / m) := by
      have hcongr : ∑ k ∈ sF, F k = freeGreenExpConst ^ 4 * ∑ k ∈ sF, Real.exp (-(m / 2) * (δ * (k : ℝ))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => by simp [F, (Finset.mem_filter.mp hk).2]
      rw [hcongr, ← mul_assoc, mul_comm δ, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum_F (by positivity)
    have hlin : (9 * freeGreenLogConst 1) ^ 4 * (2 / m) + freeGreenExpConst ^ 4 * (4 / m) =
        ((9 * freeGreenLogConst 1) ^ 4 * 2 + freeGreenExpConst ^ 4 * 4) / m := by ring
    linarith
  calc δ ^ 2 * ∑ x ∈ unitSquareSites M Δ, (latticeWickShift δ m Λ x) ^ 4
      ≤ δ ^ 2 * ∑ x ∈ unitSquareSites M Δ, F (stepDist x) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_le) (sq_nonneg δ)
    _ ≤ δ ^ 2 * (4 * (M : ℝ) * ∑ k ∈ Finset.Icc 1 M, F k) := mul_le_mul_of_nonneg_left hfib (sq_nonneg δ)
    _ = 4 * (δ * ∑ k ∈ Finset.Icc 1 M, F k) := by dsimp only [δ]; field_simp [hMpos.ne']
    _ ≤ 4 * (((9 * freeGreenLogConst 1) ^ 4 * 2 + freeGreenExpConst ^ 4 * 4) / m) :=
        mul_le_mul_of_nonneg_left hsum_all (by norm_num)
    _ = wickShiftL4Const / m := by unfold wickShiftL4Const; ring

/-- **Single-Square Boundary Deficit `L²_δ` Bound** (by Cauchy–Schwarz from `singleSquare_wickShift_l4_le`). -/
theorem singleSquare_wickShift_l2_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Δ : ℤ × ℤ) {Λ : Finset (ℤ × ℤ)} (hsub : unitSquareSites M Δ ⊆ Λ) :
    let δ : ℝ := (M : ℝ)⁻¹
    δ ^ 2 * ∑ x ∈ unitSquareSites M Δ, (latticeWickShift δ m Λ x) ^ 2 ≤ wickShiftL2Const / Real.sqrt m := by
  intro δ
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have hcard : ((unitSquareSites M Δ).card : ℝ) = (M : ℝ) ^ 2 := by exact_mod_cast card_unitSquareSites M Δ
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (unitSquareSites M Δ) (fun _ => (1 : ℝ))
    (fun x => (latticeWickShift δ m Λ x) ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, ← pow_mul] at hcs
  have h4 := singleSquare_wickShift_l4_le hM hm1 hmδ Δ hsub
  have hsq : (δ ^ 2 * ∑ x ∈ unitSquareSites M Δ, (latticeWickShift δ m Λ x) ^ 2) ^ 2 ≤
      wickShiftL4Const / m := by
    calc (δ ^ 2 * ∑ x ∈ unitSquareSites M Δ, (latticeWickShift δ m Λ x) ^ 2) ^ 2
        = δ ^ 4 * (∑ x ∈ unitSquareSites M Δ, (latticeWickShift δ m Λ x) ^ 2) ^ 2 := by ring
      _ ≤ δ ^ 4 * ((M : ℝ) ^ 2 * ∑ x ∈ unitSquareSites M Δ, (latticeWickShift δ m Λ x) ^ 4) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = δ ^ 2 * ∑ x ∈ unitSquareSites M Δ, (latticeWickShift δ m Λ x) ^ 4 := by
          dsimp only [δ]; field_simp [hMpos.ne']
      _ ≤ wickShiftL4Const / m := h4
  have hrhs_sq : (wickShiftL2Const / Real.sqrt m) ^ 2 = wickShiftL4Const / m := by
    unfold wickShiftL2Const; rw [div_pow, Real.sq_sqrt wickShiftL4Const_pos.le, Real.sq_sqrt hm.le]
  rw [← hrhs_sq] at hsq
  exact le_of_sq_le_sq hsq (by unfold wickShiftL2Const; positivity)

end

end SymmetryPhysics.QFT2D.Phi42D
