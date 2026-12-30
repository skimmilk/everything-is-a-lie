/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1NoMassGap.InfiniteVolumeBounds

/-!
# 1D Tent & Ramp Profiles and 4D Følner Test Families on `ℤ⁴`

Constructs the explicit longitudinal and transverse `(0, 1)`-plaquette Følner test families
`longTestSite R` and `transTestSite R` on `ℤ⁴` from 1D tent (`tent1D`) and asymmetric ramp
(`ramp1D`) profiles, together with exact `ℓ²` norm, boundary-remainder (`O(1 / R)`), and
unit-shift defect (`O(1 / R)`) bounds.
-/

open scoped Real BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.U1NoMassGap

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-! ### 1. 1D Tent & Asymmetric Ramp Profiles on `ℤ` -/

section Profiles1D

/-- Squared `ℓ²` norm of a finitely supported 1D profile `h : ℤ →₀ ℝ`. -/
def l2Sq1D (h : ℤ →₀ ℝ) : ℝ := h.sum fun _ c => c ^ 2

lemma l2Sq1D_nonneg (h : ℤ →₀ ℝ) : 0 ≤ l2Sq1D h := Finsupp.sum_nonneg fun _ _ => sq_nonneg _

lemma l2Sq1D_eq_sum_of_support_subset {h : ℤ →₀ ℝ} {S : Finset ℤ} (hS : h.support ⊆ S) :
    l2Sq1D h = ∑ u ∈ S, (h u) ^ 2 :=
  Finsupp.sum_of_support_subset h hS _ fun _ _ => zero_pow (by decide : 2 ≠ 0)

/-- 1D forward difference `(diff1D h)(u) = h(u) - h(u + 1)`. -/
def diff1D (h : ℤ →₀ ℝ) : ℤ →₀ ℝ :=
  h - Finsupp.mapDomain (Equiv.addRight (1 : ℤ)).symm h

@[simp] lemma diff1D_apply (h : ℤ →₀ ℝ) (u : ℤ) : diff1D h u = h u - h (u + 1) := by
  unfold diff1D
  rw [Finsupp.sub_apply, Finsupp.mapDomain_equiv_apply]; rfl

/-- 1D backward difference `(backDiff1D h)(u) = h(u - 1) - h(u)`. -/
def backDiff1D (h : ℤ →₀ ℝ) : ℤ →₀ ℝ :=
  Finsupp.mapDomain (Equiv.addRight (1 : ℤ)) h - h

@[simp] lemma backDiff1D_apply (h : ℤ →₀ ℝ) (u : ℤ) : backDiff1D h u = h (u - 1) - h u := by
  unfold backDiff1D
  rw [Finsupp.sub_apply, Finsupp.mapDomain_equiv_apply]; rfl

lemma backDiff1D_eq_shift_diff1D (h : ℤ →₀ ℝ) :
    backDiff1D h = Finsupp.mapDomain (Equiv.addRight (1 : ℤ)) (diff1D h) := by
  ext u
  rw [backDiff1D_apply, Finsupp.mapDomain_equiv_apply, diff1D_apply]
  have h1 : (Equiv.addRight (1 : ℤ)).symm u = u - 1 := rfl
  rw [h1, sub_add_cancel]

lemma l2Sq1D_mapDomain_addRight (c : ℤ) (h : ℤ →₀ ℝ) :
    l2Sq1D (Finsupp.mapDomain (Equiv.addRight c) h) = l2Sq1D h := by
  unfold l2Sq1D
  rw [Finsupp.sum_mapDomain_index_inj (Equiv.addRight c).injective]

lemma l2Sq1D_backDiff1D (h : ℤ →₀ ℝ) : l2Sq1D (backDiff1D h) = l2Sq1D (diff1D h) := by
  rw [backDiff1D_eq_shift_diff1D, l2Sq1D_mapDomain_addRight]

/-- Symmetric 1D tent profile `tent1D S u = max 0 (1 - |u| / S)` supported on `[-S, S]`. -/
def tent1D (S : ℕ) : ℤ →₀ ℝ :=
  Finsupp.onFinset (Finset.Icc (-(S : ℤ)) (S : ℤ))
    (fun u => if S = 0 then 0 else max 0 (1 - |(u : ℝ)| / (S : ℝ))) fun u hu => by
      simp only [Finset.mem_Icc]
      by_contra hOut
      apply hu
      split_ifs with hS0
      · rfl
      · have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
        have hGe : (S : ℝ) ≤ |(u : ℝ)| := by
          have h1 : (S : ℤ) < u ∨ u < -(S : ℤ) := by omega
          rcases h1 with h | h
          · exact le_trans (by exact_mod_cast h.le) (le_abs_self _)
          · have hZ : (S : ℤ) ≤ -u := by omega
            have hR : (S : ℝ) ≤ -(u : ℝ) := by exact_mod_cast hZ
            exact hR.trans (neg_le_abs _)
        exact max_eq_left (by rw [sub_nonpos, one_le_div hSpos]; exact hGe)

lemma tent1D_apply_pos {S : ℕ} (hS : 1 ≤ S) (u : ℤ) :
    tent1D S u = max 0 (1 - |(u : ℝ)| / (S : ℝ)) := by
  unfold tent1D; rw [Finsupp.onFinset_apply, if_neg (by omega)]

lemma l2Sq1D_tent1D_ge {S : ℕ} (hS : 1 ≤ S) : (S : ℝ) / 8 ≤ l2Sq1D (tent1D S) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  let K : Finset ℤ := (Finset.range ((S + 1) / 2)).image (fun k : ℕ => (k : ℤ))
  have hSub : K ⊆ (tent1D S).support := fun u hu => by
    rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    rw [Finsupp.mem_support_iff, tent1D_apply_pos hS]
    have hLe : (k : ℝ) / (S : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hSpos (by norm_num : (0 : ℝ) < 2)]
      have : k * 2 ≤ 1 * S := by omega
      exact_mod_cast this
    have hAbs : |((k : ℤ) : ℝ)| = (k : ℝ) := by simp
    rw [hAbs]; exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (le_max_of_le_right (by linarith)))
  have hSum : ∑ u ∈ K, (1 / 4 : ℝ) ≤ l2Sq1D (tent1D S) := by
    unfold l2Sq1D Finsupp.sum
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => sq_nonneg _)
    refine Finset.sum_le_sum fun u hu => ?_
    rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    rw [tent1D_apply_pos hS]
    have hLe : (k : ℝ) / (S : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hSpos (by norm_num : (0 : ℝ) < 2)]
      have : k * 2 ≤ 1 * S := by omega
      exact_mod_cast this
    have hHalf : (1 / 2 : ℝ) ≤ max 0 (1 - |((k : ℤ) : ℝ)| / (S : ℝ)) := by
      have hAbs : |((k : ℤ) : ℝ)| = (k : ℝ) := by simp
      rw [hAbs]; exact le_max_of_le_right (by linarith)
    nlinarith
  have hCard : K.card = (S + 1) / 2 := by
    dsimp only [K]; rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  rw [Finset.sum_const, hCard, nsmul_eq_mul] at hSum
  have hHalfS : (S : ℝ) / 2 ≤ ((S + 1) / 2 : ℕ) := by
    have : S ≤ 2 * ((S + 1) / 2) := by omega
    have hR : (S : ℝ) ≤ 2 * (((S + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  linarith

lemma l2Sq1D_diff1D_tent1D_le {S : ℕ} (hS : 1 ≤ S) :
    l2Sq1D (diff1D (tent1D S)) ≤ 2 / (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSupp : (diff1D (tent1D S)).support ⊆ Finset.Ico (-(S : ℤ)) (S : ℤ) := fun u hu => by
    rw [Finsupp.mem_support_iff, diff1D_apply, tent1D_apply_pos hS, tent1D_apply_pos hS] at hu
    simp only [Finset.mem_Ico]
    by_contra hOut
    apply hu
    have hCase : u < -(S : ℤ) ∨ (S : ℤ) ≤ u := by omega
    rcases hCase with h | h
    · have h1 : (S : ℝ) ≤ |(u : ℝ)| := by
        have hZ : (S : ℤ) ≤ -u := by omega
        have hR : (S : ℝ) ≤ -(u : ℝ) := by exact_mod_cast hZ
        exact hR.trans (neg_le_abs _)
      have h2 : (S : ℝ) ≤ |((u + 1 : ℤ) : ℝ)| := by
        have hZ : (S : ℤ) ≤ -(u + 1) := by omega
        have hR : (S : ℝ) ≤ -((u + 1 : ℤ) : ℝ) := by exact_mod_cast hZ
        exact hR.trans (neg_le_abs _)
      rw [max_eq_left (by rw [sub_nonpos, one_le_div hSpos]; exact h1),
        max_eq_left (by rw [sub_nonpos, one_le_div hSpos]; exact h2), sub_self]
    · have h1 : (S : ℝ) ≤ |(u : ℝ)| := le_trans (by exact_mod_cast h) (le_abs_self _)
      have h2 : (S : ℝ) ≤ |((u + 1 : ℤ) : ℝ)| := by
        have hZ : (S : ℤ) ≤ u + 1 := by omega
        exact (by exact_mod_cast hZ : (S : ℝ) ≤ ((u + 1 : ℤ) : ℝ)).trans (le_abs_self _)
      rw [max_eq_left (by rw [sub_nonpos, one_le_div hSpos]; exact h1),
        max_eq_left (by rw [sub_nonpos, one_le_div hSpos]; exact h2), sub_self]
  rw [l2Sq1D_eq_sum_of_support_subset hSupp]
  have hPt : ∀ u : ℤ, (diff1D (tent1D S) u) ^ 2 ≤ (1 / (S : ℝ)) ^ 2 := fun u => by
    rw [diff1D_apply, tent1D_apply_pos hS, tent1D_apply_pos hS]
    have hLip : |max (0 : ℝ) (1 - |(u : ℝ)| / (S : ℝ)) - max 0 (1 - |((u + 1 : ℤ) : ℝ)| / (S : ℝ))| ≤ 1 / (S : ℝ) := by
      have hMax : |max (0 : ℝ) (1 - |(u : ℝ)| / (S : ℝ)) - max 0 (1 - |((u + 1 : ℤ) : ℝ)| / (S : ℝ))| ≤
          |(1 - |(u : ℝ)| / (S : ℝ)) - (1 - |((u + 1 : ℤ) : ℝ)| / (S : ℝ))| := by
        rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
      calc |max (0 : ℝ) (1 - |(u : ℝ)| / (S : ℝ)) - max 0 (1 - |((u + 1 : ℤ) : ℝ)| / (S : ℝ))|
          ≤ |(1 - |(u : ℝ)| / (S : ℝ)) - (1 - |((u + 1 : ℤ) : ℝ)| / (S : ℝ))| := hMax
        _ = |(|((u + 1 : ℤ) : ℝ)| - |(u : ℝ)|) / (S : ℝ)| := by congr 1; ring
        _ = abs (|((u + 1 : ℤ) : ℝ)| - |(u : ℝ)|) / (S : ℝ) := by rw [abs_div, abs_of_pos hSpos]
        _ ≤ |((u + 1 : ℤ) : ℝ) - (u : ℝ)| / (S : ℝ) := div_le_div_of_nonneg_right (abs_abs_sub_abs_le _ _) hSpos.le
        _ = 1 / (S : ℝ) := by push_cast; simp
    have hSq := sq_le_sq.mpr (hLip.trans_eq (abs_of_pos (by positivity)).symm)
    simpa [sq_abs] using hSq
  calc ∑ u ∈ Finset.Ico (-(S : ℤ)) (S : ℤ), (diff1D (tent1D S) u) ^ 2
      ≤ ∑ _u ∈ Finset.Ico (-(S : ℤ)) (S : ℤ), (1 / (S : ℝ)) ^ 2 := Finset.sum_le_sum fun u _ => hPt u
    _ = ((Finset.Ico (-(S : ℤ)) (S : ℤ)).card : ℝ) * (1 / (S : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 * (S : ℝ)) * (1 / (S : ℝ)) ^ 2 := by
        congr 1; rw [Int.card_Ico]; have : (S : ℤ) - -(S : ℤ) = (2 * S : ℕ) := by omega
        rw [this, Int.toNat_natCast]; push_cast; ring
    _ = 2 / (S : ℝ) := by field_simp [hSpos.ne']

/-- Asymmetric 1D ramp profile `ramp1D R M`: linear slope `+1` on `[0, R]`, linear slope `-R/M` on
`[R, R + M]`, and `0` elsewhere. -/
def ramp1D (R M : ℕ) : ℤ →₀ ℝ :=
  Finsupp.onFinset (Finset.Icc (0 : ℤ) (R + M : ℤ))
    (fun u =>
      if 0 ≤ u ∧ u ≤ (R : ℤ) then (u : ℝ)
      else if (R : ℤ) < u ∧ u ≤ (R + M : ℤ) then
        if M = 0 then 0 else (R : ℝ) * (1 - ((u - (R : ℤ) : ℤ) : ℝ) / (M : ℝ))
      else 0) fun u hu => by
    simp only [Finset.mem_Icc]
    by_contra hOut; apply hu
    rw [if_neg (by omega), if_neg (by omega)]

lemma ramp1D_apply_pos {R M : ℕ} (hM : 1 ≤ M) (u : ℤ) :
    ramp1D R M u =
      if 0 ≤ u ∧ u ≤ (R : ℤ) then (u : ℝ)
      else if (R : ℤ) < u ∧ u ≤ (R + M : ℤ) then
        (R : ℝ) * (1 - ((u - (R : ℤ) : ℤ) : ℝ) / (M : ℝ))
      else 0 := by
  unfold ramp1D; rw [Finsupp.onFinset_apply]; split_ifs <;> [rfl; omega; rfl; rfl]

lemma diff1D_ramp1D_apply {R M : ℕ} (hM : 1 ≤ M) (u : ℤ) :
    diff1D (ramp1D R M) u =
      if 0 ≤ u ∧ u < (R : ℤ) then -1
      else if (R : ℤ) ≤ u ∧ u < (R + M : ℤ) then (R : ℝ) / (M : ℝ)
      else 0 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [diff1D_apply, ramp1D_apply_pos hM, ramp1D_apply_pos hM]
  by_cases h1 : 0 ≤ u ∧ u < (R : ℤ)
  · rw [if_pos h1, if_pos ⟨h1.1, h1.2.le⟩, if_pos ⟨by omega, by omega⟩]; push_cast; ring
  · rw [if_neg h1]
    by_cases h2 : (R : ℤ) ≤ u ∧ u < (R + M : ℤ)
    · rw [if_pos h2]
      by_cases hEq : u = (R : ℤ)
      · subst hEq
        rw [if_pos ⟨by omega, le_rfl⟩, if_neg (by omega), if_pos ⟨by omega, by omega⟩]
        push_cast; field_simp [hMpos.ne']; ring
      · rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_neg (by omega), if_pos ⟨by omega, by omega⟩]
        push_cast; field_simp [hMpos.ne']; ring
    · rw [if_neg h2]
      by_cases hNeg : u < 0
      · rw [if_neg (by omega), if_neg (by omega)]
        by_cases hM1 : u = -1
        · subst hM1; rw [if_pos ⟨by omega, by omega⟩]; simp
        · rw [if_neg (by omega), if_neg (by omega), sub_self]
      · by_cases hEnd : u = (R + M : ℤ)
        · subst hEnd
          rw [if_neg (by omega), if_pos ⟨by omega, le_rfl⟩, if_neg (by omega), if_neg (by omega)]
          push_cast; field_simp [hMpos.ne']; ring
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_self]

lemma l2Sq1D_diff1D_ramp1D_ge {R M : ℕ} (hM : 1 ≤ M) :
    (R : ℝ) ≤ l2Sq1D (diff1D (ramp1D R M)) := by
  let K : Finset ℤ := Finset.Ico (0 : ℤ) (R : ℤ)
  have hSub : K ⊆ (diff1D (ramp1D R M)).support := fun u hu => by
    rw [Finset.mem_Ico] at hu
    rw [Finsupp.mem_support_iff, diff1D_ramp1D_apply hM, if_pos hu]; norm_num
  unfold l2Sq1D Finsupp.sum
  calc (R : ℝ) = ∑ _u ∈ K, (1 : ℝ) := by
        rw [Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul, mul_one]
    _ = ∑ u ∈ K, (diff1D (ramp1D R M) u) ^ 2 := Finset.sum_congr rfl fun u hu => by
        rw [diff1D_ramp1D_apply hM, if_pos (Finset.mem_Ico.mp hu)]; norm_num
    _ ≤ ∑ u ∈ (diff1D (ramp1D R M)).support, (diff1D (ramp1D R M) u) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => sq_nonneg _

lemma l2Sq1D_ramp1D_le {R : ℕ} (hR : 1 ≤ R) :
    l2Sq1D (ramp1D R (R ^ 2)) ≤ 3 * (R : ℝ) ^ 4 := by
  have hM : 1 ≤ R ^ 2 := by nlinarith
  have hMpos : (0 : ℝ) < ((R ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSupp : (ramp1D R (R ^ 2)).support ⊆ Finset.Icc (0 : ℤ) ((R + R ^ 2 : ℕ) : ℤ) := fun u hu => by
    have h := Finsupp.mem_support_iff.mp hu
    rw [ramp1D_apply_pos hM] at h
    simp only [Finset.mem_Icc]; by_contra hOut; apply h
    rw [Nat.cast_add] at hOut
    rw [if_neg (by omega), if_neg (by omega)]
  rw [l2Sq1D_eq_sum_of_support_subset hSupp]
  have hPt : ∀ u : ℤ, (ramp1D R (R ^ 2) u) ^ 2 ≤ (R : ℝ) ^ 2 := fun u => by
    rw [ramp1D_apply_pos hM]
    split_ifs with h1 h2
    · have h0 : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast h1.1
      have hLe : (u : ℝ) ≤ (R : ℝ) := by exact_mod_cast h1.2
      nlinarith
    · have h0 : (0 : ℝ) ≤ ((u - (R : ℤ) : ℤ) : ℝ) / ((R ^ 2 : ℕ) : ℝ) := by
        have hZ : (0 : ℤ) ≤ u - (R : ℤ) := by omega
        have hR0 : (0 : ℝ) ≤ ((u - (R : ℤ) : ℤ) : ℝ) := by exact_mod_cast hZ
        exact div_nonneg hR0 hMpos.le
      have hLe1 : ((u - (R : ℤ) : ℤ) : ℝ) / ((R ^ 2 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hMpos]
        have : u - (R : ℤ) ≤ ((R ^ 2 : ℕ) : ℤ) := by omega
        exact_mod_cast this
      have hB : 0 ≤ (R : ℝ) * (1 - ((u - (R : ℤ) : ℤ) : ℝ) / ((R ^ 2 : ℕ) : ℝ)) ∧
          (R : ℝ) * (1 - ((u - (R : ℤ) : ℤ) : ℝ) / ((R ^ 2 : ℕ) : ℝ)) ≤ (R : ℝ) := by
        constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) R]
      nlinarith
    · simp
  calc ∑ u ∈ Finset.Icc (0 : ℤ) ((R + R ^ 2 : ℕ) : ℤ), (ramp1D R (R ^ 2) u) ^ 2
      ≤ ∑ _u ∈ Finset.Icc (0 : ℤ) ((R + R ^ 2 : ℕ) : ℤ), (R : ℝ) ^ 2 := Finset.sum_le_sum fun u _ => hPt u
    _ = ((Finset.Icc (0 : ℤ) ((R + R ^ 2 : ℕ) : ℤ)).card : ℝ) * (R : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((R + R ^ 2 + 1 : ℕ) : ℝ) * (R : ℝ) ^ 2 := by
        congr 1; rw [Int.card_Icc]; have : ((R + R ^ 2 : ℕ) : ℤ) + 1 - 0 = ((R + R ^ 2 + 1 : ℕ) : ℤ) := by omega
        rw [this, Int.toNat_natCast]
    _ ≤ (3 * (R : ℝ) ^ 2) * (R : ℝ) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
        push_cast; nlinarith
    _ = 3 * (R : ℝ) ^ 4 := by ring

lemma l2Sq1D_diff1D_diff1D_ramp1D_le {R : ℕ} (hR : 1 ≤ R) :
    l2Sq1D (diff1D (diff1D (ramp1D R (R ^ 2)))) ≤ 6 := by
  have hM : 1 ≤ R ^ 2 := by nlinarith
  let S : Finset ℤ := {-1, (R : ℤ) - 1, (R : ℤ) + ((R ^ 2 : ℕ) : ℤ) - 1}
  have hSupp : (diff1D (diff1D (ramp1D R (R ^ 2)))).support ⊆ S := fun u hu => by
    have h := Finsupp.mem_support_iff.mp hu
    rw [diff1D_apply, diff1D_ramp1D_apply hM, diff1D_ramp1D_apply hM] at h
    by_contra hNot
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hNot
    rcases hNot with ⟨h1, h2, h3⟩
    apply h
    split_ifs <;> first | exact sub_self _ | omega
  rw [l2Sq1D_eq_sum_of_support_subset hSupp]
  have hRatio : (R : ℝ) / ((R ^ 2 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]
    have : R ≤ R ^ 2 := by nlinarith
    exact_mod_cast this
  have hRatio0 : 0 ≤ (R : ℝ) / ((R ^ 2 : ℕ) : ℝ) := by positivity
  have hPt : ∀ u : ℤ, (diff1D (diff1D (ramp1D R (R ^ 2))) u) ^ 2 ≤ 4 := fun u => by
    rw [diff1D_apply, diff1D_ramp1D_apply hM, diff1D_ramp1D_apply hM]
    split_ifs <;> nlinarith
  have hDistinct12 : (-1 : ℤ) ≠ (R : ℤ) - 1 := by omega
  have hDistinct13 : (-1 : ℤ) ≠ (R : ℤ) + ((R ^ 2 : ℕ) : ℤ) - 1 := by omega
  have hDistinct23 : (R : ℤ) - 1 ≠ (R : ℤ) + ((R ^ 2 : ℕ) : ℤ) - 1 := by omega
  dsimp only [S]
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hDistinct12, hDistinct13⟩),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; exact hDistinct23), Finset.sum_singleton]
  have hv1 : (diff1D (diff1D (ramp1D R (R ^ 2))) (-1)) ^ 2 = 1 := by
    rw [diff1D_apply, diff1D_ramp1D_apply hM, diff1D_ramp1D_apply hM,
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]; norm_num
  have hv2 : (diff1D (diff1D (ramp1D R (R ^ 2))) ((R : ℤ) - 1)) ^ 2 ≤ 4 := hPt _
  have hv3 : (diff1D (diff1D (ramp1D R (R ^ 2))) ((R : ℤ) + ((R ^ 2 : ℕ) : ℤ) - 1)) ^ 2 ≤ 1 := by
    rw [diff1D_apply, diff1D_ramp1D_apply hM, diff1D_ramp1D_apply hM,
      if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]; nlinarith
  linarith

end Profiles1D

/-! ### 2. 4D Tensor Products & Longitudinal / Transverse Følner Test Families -/

section TensorFolner

/-- 4D tensor product `(h₀ ⊗ h₁ ⊗ h₂ ⊗ h₃)(x) = h₀(x₀) h₁(x₁) h₂(x₂) h₃(x₃)` on `SiteZ4 →₀ ℝ`. -/
def tensor4 (h₀ h₁ h₂ h₃ : ℤ →₀ ℝ) : SiteZ4 →₀ ℝ :=
  Finsupp.onFinset
    ((((h₀.support ×ˢ h₁.support) ×ˢ h₂.support) ×ˢ h₃.support).image
      fun t : ((ℤ × ℤ) × ℤ) × ℤ => ![t.1.1.1, t.1.1.2, t.1.2, t.2])
    (fun x => h₀ (x 0) * h₁ (x 1) * h₂ (x 2) * h₃ (x 3)) fun x hx => by
      have h0 : x 0 ∈ h₀.support := Finsupp.mem_support_iff.mpr fun h => hx (by simp [h])
      have h1 : x 1 ∈ h₁.support := Finsupp.mem_support_iff.mpr fun h => hx (by simp [h])
      have h2 : x 2 ∈ h₂.support := Finsupp.mem_support_iff.mpr fun h => hx (by simp [h])
      have h3 : x 3 ∈ h₃.support := Finsupp.mem_support_iff.mpr fun h => hx (by simp [h])
      refine Finset.mem_image.mpr ⟨(((x 0, x 1), x 2), x 3), by simp [h0, h1, h2, h3], ?_⟩
      ext μ; fin_cases μ <;> rfl

@[simp] lemma tensor4_apply (h₀ h₁ h₂ h₃ : ℤ →₀ ℝ) (x : SiteZ4) :
    tensor4 h₀ h₁ h₂ h₃ x = h₀ (x 0) * h₁ (x 1) * h₂ (x 2) * h₃ (x 3) :=
  Finsupp.onFinset_apply

lemma l2SqSite_tensor4 (h₀ h₁ h₂ h₃ : ℤ →₀ ℝ) :
    l2SqSite (tensor4 h₀ h₁ h₂ h₃) = l2Sq1D h₀ * l2Sq1D h₁ * l2Sq1D h₂ * l2Sq1D h₃ := by
  let S := (((h₀.support ×ˢ h₁.support) ×ˢ h₂.support) ×ˢ h₃.support).image
    fun t : ((ℤ × ℤ) × ℤ) × ℤ => ![t.1.1.1, t.1.1.2, t.1.2, t.2]
  have hSub : (tensor4 h₀ h₁ h₂ h₃).support ⊆ S := Finsupp.support_onFinset_subset
  unfold l2SqSite
  rw [Finsupp.sum_of_support_subset _ hSub (fun _ c => c ^ 2) (fun _ _ => zero_pow (by decide : 2 ≠ 0))]
  have hInj : Function.Injective (fun t : ((ℤ × ℤ) × ℤ) × ℤ => (![t.1.1.1, t.1.1.2, t.1.2, t.2] : SiteZ4)) := by
    rintro ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩ ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩ hEq
    have e0 := congrFun hEq 0; have e1 := congrFun hEq 1; have e2 := congrFun hEq 2; have e3 := congrFun hEq 3
    simp at e0 e1 e2 e3; simp [e0, e1, e2, e3]
  rw [Finset.sum_image (fun _ _ _ _ h => hInj h)]
  simp only [tensor4_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
  unfold l2Sq1D Finsupp.sum
  simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]

lemma diffSiteZ4_tensor4 (h₀ h₁ h₂ h₃ : ℤ →₀ ℝ) :
    diffSiteZ4 0 (tensor4 h₀ h₁ h₂ h₃) = tensor4 (diff1D h₀) h₁ h₂ h₃ ∧
    diffSiteZ4 1 (tensor4 h₀ h₁ h₂ h₃) = tensor4 h₀ (diff1D h₁) h₂ h₃ ∧
    diffSiteZ4 2 (tensor4 h₀ h₁ h₂ h₃) = tensor4 h₀ h₁ (diff1D h₂) h₃ ∧
    diffSiteZ4 3 (tensor4 h₀ h₁ h₂ h₃) = tensor4 h₀ h₁ h₂ (diff1D h₃) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext x; simp [stepZ4]; ring)

lemma backDiffSiteZ4_tensor4 (h₀ h₁ h₂ h₃ : ℤ →₀ ℝ) :
    backDiffSiteZ4 0 (tensor4 h₀ h₁ h₂ h₃) = tensor4 (backDiff1D h₀) h₁ h₂ h₃ ∧
    backDiffSiteZ4 1 (tensor4 h₀ h₁ h₂ h₃) = tensor4 h₀ (backDiff1D h₁) h₂ h₃ ∧
    backDiffSiteZ4 2 (tensor4 h₀ h₁ h₂ h₃) = tensor4 h₀ h₁ (backDiff1D h₂) h₃ ∧
    backDiffSiteZ4 3 (tensor4 h₀ h₁ h₂ h₃) = tensor4 h₀ h₁ h₂ (backDiff1D h₃) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext x; simp [unstepZ4]; ring)

/-- Longitudinal 1-form potential `a_R` (`μ = 0` links) and its main `(0, 1)`-plaquette profile. -/
def longPotSite (R : ℕ) : SiteZ4 →₀ ℝ :=
  tensor4 (tent1D (R ^ 2)) (ramp1D R (R ^ 2)) (tent1D (R ^ 2)) (tent1D (R ^ 2))

def longTestSite (R : ℕ) : SiteZ4 →₀ ℝ :=
  tensor4 (tent1D (R ^ 2)) (diff1D (ramp1D R (R ^ 2))) (tent1D (R ^ 2)) (tent1D (R ^ 2))

/-- Transverse 3-form potential `ω_R` (`{0, 1, 2}` cubes) and its main `(0, 1)`-plaquette profile. -/
def transPotSite (R : ℕ) : SiteZ4 →₀ ℝ :=
  tensor4 (tent1D (R ^ 2)) (tent1D (R ^ 2)) (ramp1D R (R ^ 2)) (tent1D (R ^ 2))

def transTestSite (R : ℕ) : SiteZ4 →₀ ℝ :=
  tensor4 (tent1D (R ^ 2)) (tent1D (R ^ 2)) (backDiff1D (ramp1D R (R ^ 2))) (tent1D (R ^ 2))

lemma l2SqSite_longTest_pos {R : ℕ} (hR : 1 ≤ R) : 0 < l2SqSite (longTestSite R) := by
  unfold longTestSite; rw [l2SqSite_tensor4]
  have hS : 1 ≤ R ^ 2 := by nlinarith
  have ht : 0 < l2Sq1D (tent1D (R ^ 2)) := lt_of_lt_of_le (by positivity) (l2Sq1D_tent1D_ge hS)
  have hr : 0 < l2Sq1D (diff1D (ramp1D R (R ^ 2))) := lt_of_lt_of_le (by positivity) (l2Sq1D_diff1D_ramp1D_ge hS)
  positivity

lemma l2SqSite_transTest_pos {R : ℕ} (hR : 1 ≤ R) : 0 < l2SqSite (transTestSite R) := by
  unfold transTestSite; rw [l2SqSite_tensor4, l2Sq1D_backDiff1D]
  have hS : 1 ≤ R ^ 2 := by nlinarith
  have ht : 0 < l2Sq1D (tent1D (R ^ 2)) := lt_of_lt_of_le (by positivity) (l2Sq1D_tent1D_ge hS)
  have hr : 0 < l2Sq1D (diff1D (ramp1D R (R ^ 2))) := lt_of_lt_of_le (by positivity) (l2Sq1D_diff1D_ramp1D_ge hS)
  positivity

lemma ratio_tent_ramp_le {R : ℕ} (hR : 1 ≤ R) :
    l2Sq1D (diff1D (tent1D (R ^ 2))) * l2Sq1D (ramp1D R (R ^ 2)) ≤
      (48 / (R : ℝ)) * (l2Sq1D (tent1D (R ^ 2)) * l2Sq1D (diff1D (ramp1D R (R ^ 2)))) := by
  have hS : 1 ≤ R ^ 2 := by nlinarith
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := l2Sq1D_diff1D_tent1D_le hS
  have h2 := l2Sq1D_ramp1D_le hR
  have h3 := l2Sq1D_tent1D_ge hS
  have h4 := l2Sq1D_diff1D_ramp1D_ge (R := R) hS
  have hLHS : l2Sq1D (diff1D (tent1D (R ^ 2))) * l2Sq1D (ramp1D R (R ^ 2)) ≤ 6 * (R : ℝ) ^ 2 := by
    calc _ ≤ (2 / ((R ^ 2 : ℕ) : ℝ)) * (3 * (R : ℝ) ^ 4) :=
            mul_le_mul h1 h2 (l2Sq1D_nonneg _) (by positivity)
      _ = 6 * (R : ℝ) ^ 2 := by push_cast; field_simp [hRpos.ne']; ring
  have hRHS : (48 / (R : ℝ)) * ((((R ^ 2 : ℕ) : ℝ) / 8) * (R : ℝ)) = 6 * (R : ℝ) ^ 2 := by
    push_cast; field_simp [hRpos.ne']; ring
  calc l2Sq1D (diff1D (tent1D (R ^ 2))) * l2Sq1D (ramp1D R (R ^ 2))
      ≤ (48 / (R : ℝ)) * ((((R ^ 2 : ℕ) : ℝ) / 8) * (R : ℝ)) := hLHS.trans_eq hRHS.symm
    _ ≤ (48 / (R : ℝ)) * (l2Sq1D (tent1D (R ^ 2)) * l2Sq1D (diff1D (ramp1D R (R ^ 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h3 h4 (by positivity) (l2Sq1D_nonneg _)) (by positivity)

lemma diffSiteZ4_longTest_le {R : ℕ} (hR : 1 ≤ R) (μ : Fin 4) :
    l2SqSite (diffSiteZ4 μ (longTestSite R)) ≤ (16 / (R : ℝ)) * l2SqSite (longTestSite R) := by
  have hS : 1 ≤ R ^ 2 := by nlinarith
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTentRatio : l2Sq1D (diff1D (tent1D (R ^ 2))) ≤ (16 / (R : ℝ)) * l2Sq1D (tent1D (R ^ 2)) := by
    have h1 := l2Sq1D_diff1D_tent1D_le hS; have h2 := l2Sq1D_tent1D_ge hS
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hStep : 2 / ((R ^ 2 : ℕ) : ℝ) ≤ (16 / (R : ℝ)) * (((R ^ 2 : ℕ) : ℝ) / 8) := by
      push_cast; rw [div_le_iff₀ (by positivity)]
      have : (16 / (R : ℝ)) * ((R : ℝ) ^ 2 / 8) * (R : ℝ) ^ 2 = 2 * (R : ℝ) ^ 3 := by field_simp [hRpos.ne']; ring
      rw [this]; nlinarith
    exact h1.trans (hStep.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  have hRampRatio : l2Sq1D (diff1D (diff1D (ramp1D R (R ^ 2)))) ≤ (16 / (R : ℝ)) * l2Sq1D (diff1D (ramp1D R (R ^ 2))) := by
    have h1 := l2Sq1D_diff1D_diff1D_ramp1D_le hR; have h2 := l2Sq1D_diff1D_ramp1D_ge (R := R) hS
    have hStep : (6 : ℝ) ≤ (16 / (R : ℝ)) * (R : ℝ) := by rw [div_mul_cancel₀ _ hRpos.ne']; norm_num
    exact h1.trans (hStep.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  unfold longTestSite
  have hD := diffSiteZ4_tensor4 (tent1D (R ^ 2)) (diff1D (ramp1D R (R ^ 2))) (tent1D (R ^ 2)) (tent1D (R ^ 2))
  have hμCases : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
  rcases hμCases with rfl | rfl | rfl | rfl
  · rw [hD.1, l2SqSite_tensor4, l2SqSite_tensor4]
    have h0 := l2Sq1D_nonneg (diff1D (ramp1D R (R ^ 2))); have ht := l2Sq1D_nonneg (tent1D (R ^ 2))
    have := mul_le_mul_of_nonneg_right hTentRatio (mul_nonneg h0 (mul_nonneg ht ht)); linarith
  · rw [hD.2.1, l2SqSite_tensor4, l2SqSite_tensor4]
    have ht := l2Sq1D_nonneg (tent1D (R ^ 2))
    have := mul_le_mul_of_nonneg_right hRampRatio (mul_nonneg ht (mul_nonneg ht ht)); linarith
  · rw [hD.2.2.1, l2SqSite_tensor4, l2SqSite_tensor4]
    have h0 := l2Sq1D_nonneg (diff1D (ramp1D R (R ^ 2))); have ht := l2Sq1D_nonneg (tent1D (R ^ 2))
    have := mul_le_mul_of_nonneg_right hTentRatio (mul_nonneg h0 (mul_nonneg ht ht)); linarith
  · rw [hD.2.2.2, l2SqSite_tensor4, l2SqSite_tensor4]
    have h0 := l2Sq1D_nonneg (diff1D (ramp1D R (R ^ 2))); have ht := l2Sq1D_nonneg (tent1D (R ^ 2))
    have := mul_le_mul_of_nonneg_right hTentRatio (mul_nonneg h0 (mul_nonneg ht ht)); linarith

lemma diffSiteZ4_transTest_le {R : ℕ} (hR : 1 ≤ R) (μ : Fin 4) :
    l2SqSite (diffSiteZ4 μ (transTestSite R)) ≤ (16 / (R : ℝ)) * l2SqSite (transTestSite R) := by
  have hS : 1 ≤ R ^ 2 := by nlinarith
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTentRatio : l2Sq1D (diff1D (tent1D (R ^ 2))) ≤ (16 / (R : ℝ)) * l2Sq1D (tent1D (R ^ 2)) := by
    have h1 := l2Sq1D_diff1D_tent1D_le hS; have h2 := l2Sq1D_tent1D_ge hS
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hStep : 2 / ((R ^ 2 : ℕ) : ℝ) ≤ (16 / (R : ℝ)) * (((R ^ 2 : ℕ) : ℝ) / 8) := by
      push_cast; rw [div_le_iff₀ (by positivity)]
      have : (16 / (R : ℝ)) * ((R : ℝ) ^ 2 / 8) * (R : ℝ) ^ 2 = 2 * (R : ℝ) ^ 3 := by field_simp [hRpos.ne']; ring
      rw [this]; nlinarith
    exact h1.trans (hStep.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  have hRampRatio : l2Sq1D (diff1D (backDiff1D (ramp1D R (R ^ 2)))) ≤
      (16 / (R : ℝ)) * l2Sq1D (backDiff1D (ramp1D R (R ^ 2))) := by
    have hComm : diff1D (backDiff1D (ramp1D R (R ^ 2))) =
        Finsupp.mapDomain (Equiv.addRight (1 : ℤ)) (diff1D (diff1D (ramp1D R (R ^ 2)))) := by
      ext u
      rw [diff1D_apply, backDiff1D_apply, backDiff1D_apply, Finsupp.mapDomain_equiv_apply,
        diff1D_apply, diff1D_apply, diff1D_apply]
      have hSymm : (Equiv.addRight (1 : ℤ)).symm u = u - 1 := rfl
      rw [hSymm, sub_add_cancel, add_sub_cancel_right]
    rw [hComm, l2Sq1D_mapDomain_addRight, l2Sq1D_backDiff1D]
    have h1 := l2Sq1D_diff1D_diff1D_ramp1D_le hR; have h2 := l2Sq1D_diff1D_ramp1D_ge (R := R) hS
    have hStep : (6 : ℝ) ≤ (16 / (R : ℝ)) * (R : ℝ) := by rw [div_mul_cancel₀ _ hRpos.ne']; norm_num
    exact h1.trans (hStep.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  unfold transTestSite
  have hD := diffSiteZ4_tensor4 (tent1D (R ^ 2)) (tent1D (R ^ 2)) (backDiff1D (ramp1D R (R ^ 2))) (tent1D (R ^ 2))
  have hμCases : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
  rcases hμCases with rfl | rfl | rfl | rfl
  · rw [hD.1, l2SqSite_tensor4, l2SqSite_tensor4]
    have h0 := l2Sq1D_nonneg (backDiff1D (ramp1D R (R ^ 2))); have ht := l2Sq1D_nonneg (tent1D (R ^ 2))
    have := mul_le_mul_of_nonneg_right hTentRatio (mul_nonneg h0 (mul_nonneg ht ht)); linarith
  · rw [hD.2.1, l2SqSite_tensor4, l2SqSite_tensor4]
    have h0 := l2Sq1D_nonneg (backDiff1D (ramp1D R (R ^ 2))); have ht := l2Sq1D_nonneg (tent1D (R ^ 2))
    have := mul_le_mul_of_nonneg_right hTentRatio (mul_nonneg h0 (mul_nonneg ht ht)); linarith
  · rw [hD.2.2.1, l2SqSite_tensor4, l2SqSite_tensor4]
    have ht := l2Sq1D_nonneg (tent1D (R ^ 2))
    have := mul_le_mul_of_nonneg_right hRampRatio (mul_nonneg ht (mul_nonneg ht ht)); linarith
  · rw [hD.2.2.2, l2SqSite_tensor4, l2SqSite_tensor4]
    have h0 := l2Sq1D_nonneg (backDiff1D (ramp1D R (R ^ 2))); have ht := l2Sq1D_nonneg (tent1D (R ^ 2))
    have := mul_le_mul_of_nonneg_right hTentRatio (mul_nonneg h0 (mul_nonneg ht ht)); linarith

end TensorFolner

end
end SymmetryPhysics.LatticeGauge.U1NoMassGap
