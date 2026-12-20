/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DChessboardBound

/-!
# Volume-Uniform Exponential `φ`- and `:φ³:`-Bounds on `[-R, R]²`

Embeds bounded compactly supported functions on `ℝ²` into the periodic tori `T²_{2^k}`
(`2 * R + 2 ≤ 2 ^ k`) via `torusEmbed`, defines the smeared torus fields `phiTorus` and
`cubicTorus`, and combines the 2D Chessboard Inequality (`chessboard_exp_phi_unitCell`,
`chessboard_exp_cubic_unitCell`) with translation invariance and finite-square convexity of `exp`
to obtain volume-uniform (`k`-independent) exponential bounds on `[-R, R]²`:
- `torus_exp_phi_uniform_le`
- `torus_exp_cubic_uniform_le`
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Torus Embedding and Smeared Observables on `T²_{2^k}` -/

/-- Periodic embedding of a compactly supported function `f : ℝ × ℝ → ℝ` onto the unit-scaled
torus `unitSquare = [0, 1]²` representing `(-L/2, L/2]² ⊆ T²_L`. -/
def torusEmbed (L : ℕ) (f : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  f (if y.1 ≤ 1 / 2 then (L : ℝ) * y.1 else (L : ℝ) * (y.1 - 1),
     if y.2 ≤ 1 / 2 then (L : ℝ) * y.2 else (L : ℝ) * (y.2 - 1))

theorem measurable_torusEmbed (L : ℕ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) : Measurable (torusEmbed L f) :=
  hf.comp ((Measurable.ite (measurableSet_Iic.preimage measurable_fst) (measurable_fst.const_mul (L : ℝ))
      ((measurable_fst.sub measurable_const).const_mul (L : ℝ))).prodMk
    (Measurable.ite (measurableSet_Iic.preimage measurable_snd) (measurable_snd.const_mul (L : ℝ))
      ((measurable_snd.sub measurable_const).const_mul (L : ℝ))))

theorem abs_torusEmbed_le (L : ℕ) {f : ℝ × ℝ → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) (y : ℝ × ℝ) :
    |torusEmbed L f y| ≤ M := hf _

/-- Smeared field `φ_{T²_{2^k}}(f)` for a bounded measurable `f : ℝ × ℝ → ℝ` on `T²_{2^k}`. -/
def phiTorus (k : ℕ) {m : ℝ} (hm : 0 < m) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x, |f x| ≤ M) : GFFSample → ℝ :=
  phiSmeared (torusMass (2 ^ k) m) (by unfold torusMass; positivity)
    ((measurable_torusEmbed (2 ^ k) hf_meas).const_mul (((2 ^ k : ℕ) : ℝ) ^ 2))
    (mul_nonneg (sq_nonneg _) hM)
    (fun y _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ hf_bd y) (sq_nonneg _))

/-- Smeared cubic Wick power `:φ³:_{T²_{2^k}}(g)` for a bounded measurable `g : ℝ × ℝ → ℝ` on `T²_{2^k}`. -/
def cubicTorus (k : ℕ) {m : ℝ} (hm : 0 < m) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ x, |g x| ≤ M) : GFFSample → ℝ :=
  fun ω => ((2 ^ k : ℕ) : ℝ) ^ 2 *
    wickSmeared3LimitRep (torusMass (2 ^ k) m) (by unfold torusMass; positivity)
      (measurable_torusEmbed (2 ^ k) hg_meas) hM (fun y _ => abs_torusEmbed_le _ hg_bd y) ω

theorem measurable_phiTorus (k : ℕ) {m : ℝ} (hm : 0 < m) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x, |f x| ≤ M) : Measurable (phiTorus k hm hf_meas hM hf_bd) :=
  measurable_phiSmeared _ _ _ _ _

theorem measurable_cubicTorus (k : ℕ) {m : ℝ} (hm : 0 < m) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ x, |g x| ≤ M) : Measurable (cubicTorus k hm hg_meas hM hg_bd) :=
  (measurable_wickSmeared3LimitRep _ _ _ _ _).const_mul _

/-! ### 2. Cell Decomposition Helpers -/

private lemma lintegral_exp_sum_le_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i : ι, X i ω)) ∂μ ≤
      ((Fintype.card ι : ℝ≥0∞))⁻¹ * ∑ i : ι, ∫⁻ ω, ENNReal.ofReal (Real.exp ((Fintype.card ι : ℝ) * X i ω)) ∂μ := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (∑ i : ι, X i ω)) ≤
      ((Fintype.card ι : ℝ≥0∞))⁻¹ * ∑ i : ι, ENNReal.ofReal (Real.exp ((Fintype.card ι : ℝ) * X i ω)) := fun ω => by
    have hconv := ConvexOn.map_sum_le (convexOn_exp) (t := Finset.univ)
      (w := fun _ : ι => ((Fintype.card ι : ℝ))⁻¹) (p := fun i => (Fintype.card ι : ℝ) * X i ω)
      (fun _ _ => by positivity) (by simp [hn_pos.ne']) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel_left₀ hn_pos.ne'] at hconv
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le),
      ← ENNReal.ofReal_natCast (Fintype.card ι), ← ENNReal.ofReal_inv_of_pos hn_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le)]
    exact ENNReal.ofReal_le_ofReal hconv
  refine (lintegral_mono hpt).trans_eq ?_
  have hm_i : ∀ i : ι, Measurable fun ω => ENNReal.ofReal (Real.exp ((Fintype.card ι : ℝ) * X i ω)) := fun i =>
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ((hX i).const_mul _))
  rw [lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun i _ => hm_i i),
    lintegral_finsetSum Finset.univ fun i _ => hm_i i]

private def cellBox (R : ℕ) (q : Fin (2 * R) × Fin (2 * R)) : Set (ℝ × ℝ) :=
  Set.Ico ((q.1.1 : ℝ) - (R : ℝ)) ((q.1.1 : ℝ) - (R : ℝ) + 1) ×ˢ
  Set.Ico ((q.2.1 : ℝ) - (R : ℝ)) ((q.2.1 : ℝ) - (R : ℝ) + 1)

private def cellRestrict (R : ℕ) (f : ℝ × ℝ → ℝ) (q : Fin (2 * R) × Fin (2 * R)) : ℝ × ℝ → ℝ :=
  Set.indicator (cellBox R q) f

private lemma measurable_cellRestrict (R : ℕ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) (q : Fin (2 * R) × Fin (2 * R)) :
    Measurable (cellRestrict R f q) :=
  hf.indicator (measurableSet_Ico.prod measurableSet_Ico)

private lemma abs_cellRestrict_le (R : ℕ) {f : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x, |f x| ≤ M)
    (q : Fin (2 * R) × Fin (2 * R)) (x : ℝ × ℝ) : |cellRestrict R f q x| ≤ M := by
  unfold cellRestrict; by_cases hx : x ∈ cellBox R q
  · rw [Set.indicator_of_mem hx]; exact hf_bd x
  · rw [Set.indicator_of_notMem hx, abs_zero]; exact hM

private lemma sum_cellRestrict (R : ℕ) {f : ℝ × ℝ → ℝ}
    (hf_supp : ∀ x : ℝ × ℝ, (x.1 < -(R : ℝ) ∨ (R : ℝ) ≤ x.1 ∨ x.2 < -(R : ℝ) ∨ (R : ℝ) ≤ x.2) → f x = 0)
    (x : ℝ × ℝ) : f x = ∑ q : Fin (2 * R) × Fin (2 * R), cellRestrict R f q x := by
  by_cases hx : -(R : ℝ) ≤ x.1 ∧ x.1 < (R : ℝ) ∧ -(R : ℝ) ≤ x.2 ∧ x.2 < (R : ℝ)
  · have hi_nn : 0 ≤ ⌊x.1 + (R : ℝ)⌋ := Int.floor_nonneg.mpr (by linarith)
    have hj_nn : 0 ≤ ⌊x.2 + (R : ℝ)⌋ := Int.floor_nonneg.mpr (by linarith)
    have hi_lt : ⌊x.1 + (R : ℝ)⌋.toNat < 2 * R := by
      have h1 : (⌊x.1 + (R : ℝ)⌋ : ℝ) < (2 * R : ℝ) := (Int.floor_le _).trans_lt (by linarith)
      have h2 : ⌊x.1 + (R : ℝ)⌋ < (2 * R : ℤ) := by exact_mod_cast h1
      omega
    have hj_lt : ⌊x.2 + (R : ℝ)⌋.toNat < 2 * R := by
      have h1 : (⌊x.2 + (R : ℝ)⌋ : ℝ) < (2 * R : ℝ) := (Int.floor_le _).trans_lt (by linarith)
      have h2 : ⌊x.2 + (R : ℝ)⌋ < (2 * R : ℤ) := by exact_mod_cast h1
      omega
    let q₀ : Fin (2 * R) × Fin (2 * R) := (⟨⌊x.1 + (R : ℝ)⌋.toNat, hi_lt⟩, ⟨⌊x.2 + (R : ℝ)⌋.toNat, hj_lt⟩)
    have hmem : x ∈ cellBox R q₀ := by
      have h1 : (q₀.1.1 : ℝ) = (⌊x.1 + (R : ℝ)⌋ : ℝ) := by dsimp [q₀]; exact_mod_cast Int.toNat_of_nonneg hi_nn
      have h2 : (q₀.2.1 : ℝ) = (⌊x.2 + (R : ℝ)⌋ : ℝ) := by dsimp [q₀]; exact_mod_cast Int.toNat_of_nonneg hj_nn
      exact ⟨⟨by linarith [Int.floor_le (x.1 + (R : ℝ))], by linarith [Int.lt_floor_add_one (x.1 + (R : ℝ))]⟩,
             ⟨by linarith [Int.floor_le (x.2 + (R : ℝ))], by linarith [Int.lt_floor_add_one (x.2 + (R : ℝ))]⟩⟩
    rw [Finset.sum_eq_single q₀ (fun q _ hq => by
      unfold cellRestrict; rw [Set.indicator_of_notMem]; intro hmq; apply hq; ext
      · have h1 := hmem.1; have h2 := hmq.1
        have ha : (q.1.1 : ℤ) < (q₀.1.1 : ℤ) + 1 := by exact_mod_cast (by linarith [h1.2, h2.1] : (q.1.1 : ℝ) < (q₀.1.1 : ℝ) + 1)
        have hb : (q₀.1.1 : ℤ) < (q.1.1 : ℤ) + 1 := by exact_mod_cast (by linarith [h1.1, h2.2] : (q₀.1.1 : ℝ) < (q.1.1 : ℝ) + 1)
        omega
      · have h1 := hmem.2; have h2 := hmq.2
        have ha : (q.2.1 : ℤ) < (q₀.2.1 : ℤ) + 1 := by exact_mod_cast (by linarith [h1.2, h2.1] : (q.2.1 : ℝ) < (q₀.2.1 : ℝ) + 1)
        have hb : (q₀.2.1 : ℤ) < (q.2.1 : ℤ) + 1 := by exact_mod_cast (by linarith [h1.1, h2.2] : (q₀.2.1 : ℝ) < (q.2.1 : ℝ) + 1)
        omega) (fun h => absurd (Finset.mem_univ _) h)]
    unfold cellRestrict; rw [Set.indicator_of_mem hmem]
  · push Not at hx
    have hf0 : f x = 0 := hf_supp x (by
      by_cases h1 : x.1 < -(R : ℝ); · exact Or.inl h1
      · push Not at h1; by_cases h2 : (R : ℝ) ≤ x.1; · exact Or.inr (Or.inl h2)
        · push Not at h2; by_cases h3 : x.2 < -(R : ℝ); · exact Or.inr (Or.inr (Or.inl h3))
          · push Not at h3; exact Or.inr (Or.inr (Or.inr (hx h1 h2 h3))))
    rw [hf0]; symm; refine Finset.sum_eq_zero fun q _ => ?_
    unfold cellRestrict; rw [Set.indicator_of_notMem]; intro hm
    have hq1 : (q.1.1 : ℝ) + 1 ≤ (2 * R : ℝ) := by exact_mod_cast q.1.isLt
    have hq2 : (q.2.1 : ℝ) + 1 ≤ (2 * R : ℝ) := by exact_mod_cast q.2.isLt
    have hle1 : -(R : ℝ) ≤ x.1 := by linarith [hm.1.1, Nat.cast_nonneg (α := ℝ) q.1.1]
    have hlt1 : x.1 < (R : ℝ) := by linarith [hm.1.2]
    have hle2 : -(R : ℝ) ≤ x.2 := by linarith [hm.2.1, Nat.cast_nonneg (α := ℝ) q.2.1]
    have hlt2 : x.2 < (R : ℝ) := by linarith [hm.2.2]
    linarith [hx hle1 hlt1 hle2]

private lemma openUnitSquare_ae_mem :
    ∀ᵐ y : ℝ × ℝ ∂(volume.restrict unitSquare), y.1 < 1 ∧ y.2 < 1 := by
  have hz1 : volume {y : ℝ × ℝ | y.1 = 1} = 0 := by
    rw [show {y : ℝ × ℝ | y.1 = 1} = {(1 : ℝ)} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hz2 : volume {y : ℝ × ℝ | y.2 = 1} = 0 := by
    rw [show {y : ℝ × ℝ | y.2 = 1} = (Set.univ : Set ℝ) ×ˢ {(1 : ℝ)} by ext ⟨a, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  filter_upwards [ae_restrict_mem measurableSet_unitSquare,
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz1 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 1),
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz2 : ∀ᵐ y : ℝ × ℝ, y.2 ≠ 1)] with y hy h1 h2
  exact ⟨lt_of_le_of_ne hy.1.2 h1, lt_of_le_of_ne hy.2.2 h2⟩

private lemma torusEmbed_cellRestrict_shift (L R : ℕ) (hL : 2 * R + 2 ≤ L)
    (q : Fin (2 * R) × Fin (2 * R)) (f : ℝ × ℝ → ℝ) :
    let a : ℝ × ℝ := (((q.1.1 : ℤ) - (R : ℤ) : ℝ) / (L : ℝ), ((q.2.1 : ℤ) - (R : ℤ) : ℝ) / (L : ℝ))
    (∀ y' ∈ unitSquare, y'.1 < 1 → ((L : ℝ))⁻¹ < y'.1 →
      torusEmbed L (cellRestrict R f q) (fractPt (y'.1 + a.1, y'.2 + a.2)) = 0) ∧
    (∀ y' ∈ unitSquare, y'.2 < 1 → ((L : ℝ))⁻¹ < y'.2 →
      torusEmbed L (cellRestrict R f q) (fractPt (y'.1 + a.1, y'.2 + a.2)) = 0) := by
  intro a
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have h1d : ∀ (idx : Fin (2 * R)) (t : ℝ), t ∈ Set.Ico (0 : ℝ) 1 → (L : ℝ)⁻¹ < t →
      let c : ℝ := ((idx.1 : ℤ) - (R : ℤ) : ℝ) / (L : ℝ)
      let u := Int.fract (t + c)
      let x := if u ≤ 1 / 2 then (L : ℝ) * u else (L : ℝ) * (u - 1)
      x ∉ Set.Ico ((idx.1 : ℝ) - (R : ℝ)) ((idx.1 : ℝ) - (R : ℝ) + 1) := fun idx t ht hgt => by
    intro c u x hx
    have hx_mod : ∃ z : ℤ, x = (L : ℝ) * (t + c + (z : ℝ)) := by
      dsimp only [x, u]; split_ifs
      · exact ⟨-⌊t + c⌋, by rw [Int.fract]; push_cast; ring⟩
      · exact ⟨-⌊t + c⌋ - 1, by rw [Int.fract]; push_cast; ring⟩
    obtain ⟨z, hz⟩ := hx_mod
    have hc_mul : (L : ℝ) * c = (idx.1 : ℝ) - (R : ℝ) := by dsimp only [c]; push_cast; field_simp [hLpos.ne']
    have hdiff : (L : ℝ) * t + (L : ℝ) * (z : ℝ) = x - ((idx.1 : ℝ) - (R : ℝ)) := by rw [hz]; linear_combination -hc_mul
    have hLt_gt : 1 < (L : ℝ) * t := by rwa [inv_lt_iff_one_lt_mul₀' hLpos] at hgt
    have hLt_lt : (L : ℝ) * t < (L : ℝ) := by nlinarith [ht.2]
    have hbd1 : 0 ≤ (L : ℝ) * t + (L : ℝ) * (z : ℝ) := by linarith [hx.1]
    have hbd2 : (L : ℝ) * t + (L : ℝ) * (z : ℝ) < 1 := by linarith [hx.2]
    have hz_neg : z ≤ -1 := by
      by_contra h0; push Not at h0
      have hz0 : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 0 ≤ z)
      nlinarith
    have hz_ge : -1 ≤ z := by
      by_contra hm2; push Not at hm2
      have hzm2 : (z : ℝ) ≤ -2 := by exact_mod_cast (by omega : z ≤ -2)
      nlinarith
    have hzeq : z = -1 := by omega
    rw [hzeq] at hbd1; push_cast at hbd1; linarith
  exact ⟨fun y' hy' hlt hgt => by unfold torusEmbed cellRestrict; rw [Set.indicator_of_notMem]; intro h; exact h1d q.1 y'.1 ⟨hy'.1.1, hlt⟩ hgt h.1,
         fun y' hy' hlt hgt => by unfold torusEmbed cellRestrict; rw [Set.indicator_of_notMem]; intro h; exact h1d q.2 y'.2 ⟨hy'.2.1, hlt⟩ hgt h.2⟩

private lemma wickSmearedLimit_finset_sum_cell {m : ℝ} (hm : 0 < m) {d : ℕ} (hd : 1 ≤ d)
    (L R : ℕ) (c : ℝ) (hc0 : 0 ≤ c) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x, |f x| ≤ M)
    (hf_supp : ∀ x : ℝ × ℝ, (x.1 < -(R : ℝ) ∨ (R : ℝ) ≤ x.1 ∨ x.2 < -(R : ℝ) ∨ (R : ℝ) ≤ x.2) → f x = 0) :
    wickSmearedLimit m hm hd ((measurable_torusEmbed L hf_meas).const_mul c) (mul_nonneg hc0 hM)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le L hf_bd y) hc0) =
    ∑ q : Fin (2 * R) × Fin (2 * R),
      wickSmearedLimit m hm hd ((measurable_torusEmbed L (measurable_cellRestrict R hf_meas q)).const_mul c) (mul_nonneg hc0 hM)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le L (abs_cellRestrict_le R hM hf_bd q) y) hc0) := by
  refine tendsto_nhds_unique (tendsto_wickSmearedLp m hm hd _ _ _)
    ((tendsto_finsetSum Finset.univ fun q _ => tendsto_wickSmearedLp m hm hd _ _ _).congr fun N => Lp.ext ?_)
  filter_upwards [MemLp.coeFn_toLp (memLp_wickSmeared m hm N d ((measurable_torusEmbed L hf_meas).const_mul c) (mul_nonneg hc0 hM)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le L hf_bd y) hc0) 2 (by simp)),
    lp_coeFn_finset_sum Finset.univ (fun q : Fin (2 * R) × Fin (2 * R) =>
      wickSmearedLp m hm N d ((measurable_torusEmbed L (measurable_cellRestrict R hf_meas q)).const_mul c) (mul_nonneg hc0 hM)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le L (abs_cellRestrict_le R hM hf_bd q) y) hc0)),
    ae_all_iff.mpr fun q : Fin (2 * R) × Fin (2 * R) => MemLp.coeFn_toLp (memLp_wickSmeared m hm N d
      ((measurable_torusEmbed L (measurable_cellRestrict R hf_meas q)).const_mul c) (mul_nonneg hc0 hM)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le L (abs_cellRestrict_le R hM hf_bd q) y) hc0) 2 (by simp))] with ω h1 h2 h3
  dsimp only [wickSmearedLp] at h1 h2 h3 ⊢; rw [h1, h2]; simp_rw [h3]; unfold wickSmeared
  have hcont : Continuous fun x : ℝ × ℝ => wickPoly d (gffVar m N) (gffCutoff N ω x) :=
    (continuous_wickPoly d _).comp (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_fourierBasis2D _))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hcont.continuousOn
  rw [← integral_finsetSum Finset.univ
    (f := fun q x => wickPoly d (gffVar m N) (gffCutoff N ω x) * (c * torusEmbed L (cellRestrict R f q) x))
    fun q _ => (integrableOn_const (C := max C 0 * (c * M)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      (hcont.measurable.mul ((measurable_torusEmbed L (measurable_cellRestrict R hf_meas q)).const_mul c)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hc0]
        exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hC y hy : |_| ≤ C).trans (le_max_left _ _))
          (mul_le_mul_of_nonneg_left (abs_torusEmbed_le L (abs_cellRestrict_le R hM hf_bd q) y) hc0)
          (mul_nonneg hc0 (abs_nonneg _)) (le_max_right _ _))]
  exact setIntegral_congr_fun measurableSet_unitSquare fun y _ => by
    dsimp only; unfold torusEmbed; rw [sum_cellRestrict R hf_supp, Finset.mul_sum, Finset.mul_sum]

/-! ### 3. Volume-Uniform Exponential Bounds on `[-R, R]²` -/

/-- **Volume-Uniform Exponential `φ`-Bound on `[-R, R]²`:**
for every `m > 0`, `lam > 0`, `R ≥ 1`, `k` with `2 * R + 2 ≤ 2 ^ k`, and every bounded measurable
`f : ℝ × ℝ → ℝ` supported in `[-R, R)²` with `|f| ≤ M`,
`∫ exp(φ_{T²_{2^k}}(f)) ∂torusMeasure ≤ √(neuExpBound m (2*lam) 0) * exp(((2R)² * M / m)²)` —
completely independent of `k`. -/
theorem torus_exp_phi_uniform_le {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x, |f x| ≤ M)
    (hf_supp : ∀ x : ℝ × ℝ, (x.1 < -(R : ℝ) ∨ (R : ℝ) ≤ x.1 ∨ x.2 < -(R : ℝ) ∨ (R : ℝ) ≤ x.2) → f x = 0) :
    let hL : 0 < 2 ^ k := by positivity
    Integrable (fun ω => Real.exp (phiTorus k hm hf_meas hM hf_bd ω)) (torusMeasure (2 ^ k) hL m hm lam hlam.le) ∧
      ∫ ω, Real.exp (phiTorus k hm hf_meas hM hf_bd ω) ∂torusMeasure (2 ^ k) hL m hm lam hlam.le ≤
        Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((((2 * R) ^ 2 : ℝ) * M / m) ^ 2) := by
  intro hL
  have hLm : 0 < torusMass (2 ^ k) m := by unfold torusMass; positivity
  have hlamL : 0 ≤ torusCoupling (2 ^ k) lam := by unfold torusCoupling; positivity
  let μ := torusMeasure (2 ^ k) hL m hm lam hlam.le
  let cL : ℝ := ((2 ^ k : ℕ) : ℝ) ^ 2
  have hcL : 0 ≤ cL := sq_nonneg _
  let Q : Type := Fin (2 * R) × Fin (2 * R)
  have : Nonempty Q := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hcard : Fintype.card Q = (2 * R) ^ 2 := by simp [Q, sq]
  have hcardR : (Fintype.card Q : ℝ) = ((2 * R) ^ 2 : ℝ) := by rw [hcard]; push_cast; rfl
  let fq : Q → ℝ × ℝ → ℝ := cellRestrict R f
  have hfq_m : ∀ q, Measurable (fq q) := measurable_cellRestrict R hf_meas
  have hfq_bd : ∀ q x, |fq q x| ≤ M := abs_cellRestrict_le R hM hf_bd
  have hphi_sum : phiTorus k hm hf_meas hM hf_bd =ᵐ[gffMeasure (torusMass (2 ^ k) m) hLm]
      fun ω => ∑ q : Q, phiTorus k hm (hfq_m q) hM (hfq_bd q) ω := by
    have hLp := wickSmearedLimit_finset_sum_cell hLm (by omega : 1 ≤ 1) (2 ^ k) R cL hcL hf_meas hM hf_bd hf_supp
    filter_upwards [phiSmeared_ae_eq (torusMass (2 ^ k) m) hLm ((measurable_torusEmbed (2 ^ k) hf_meas).const_mul cL) (mul_nonneg hcL hM)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ hf_bd y) hcL),
      lp_coeFn_finset_sum Finset.univ (fun q : Q => wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 1)
        ((measurable_torusEmbed (2 ^ k) (hfq_m q)).const_mul cL) (mul_nonneg hcL hM)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (hfq_bd q) y) hcL)),
      ae_all_iff.mpr fun q : Q => phiSmeared_ae_eq (torusMass (2 ^ k) m) hLm
        ((measurable_torusEmbed (2 ^ k) (hfq_m q)).const_mul cL) (mul_nonneg hcL hM)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (hfq_bd q) y) hcL)] with ω h1 h2 h3
    unfold phiTorus; rw [h1, hLp, h2]; exact Finset.sum_congr rfl fun q _ => (h3 q).symm
  have hcell_bd : ∀ q : Q, ∫⁻ ω, ENNReal.ofReal (Real.exp (((Fintype.card Q : ℝ)) * phiTorus k hm (hfq_m q) hM (hfq_bd q) ω)) ∂μ ≤
      ENNReal.ofReal (Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((((2 * R) ^ 2 : ℝ) * M / m) ^ 2)) := fun q => by
    let a : ℝ × ℝ := (((q.1.1 : ℤ) - (R : ℤ) : ℝ) / ((2 ^ k : ℕ) : ℝ), ((q.2.1 : ℤ) - (R : ℤ) : ℝ) / ((2 ^ k : ℕ) : ℝ))
    let shift : ℝ × ℝ → ℝ × ℝ := fun y => fractPt (y.1 + a.1, y.2 + a.2)
    have hshift_m : Measurable shift := measurable_fractPt.comp ((measurable_fst.add measurable_const).prodMk (measurable_snd.add measurable_const))
    let hq : ℝ × ℝ → ℝ := fun y => if y.1 < 1 ∧ y.2 < 1 then (Fintype.card Q : ℝ) * torusEmbed (2 ^ k) (fq q) (shift y) else 0
    have hhq_m : Measurable hq := Measurable.ite ((measurableSet_Iio.preimage measurable_fst).inter (measurableSet_Iio.preimage measurable_snd))
      (((measurable_torusEmbed (2 ^ k) (hfq_m q)).comp hshift_m).const_mul _) measurable_const
    have hM' : 0 ≤ ((2 * R) ^ 2 : ℝ) * M := mul_nonneg (sq_nonneg _) hM
    have hhq_bd : ∀ y ∈ unitSquare, |hq y| ≤ ((2 * R) ^ 2 : ℝ) * M := fun y _ => by
      dsimp only [hq]; split_ifs
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hcardR]
        exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (hfq_bd q) _) (sq_nonneg _)
      · simpa using hM'
    have hsupp := torusEmbed_cellRestrict_shift (2 ^ k) R hk q f
    have hhq_s1 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.1 → hq y = 0 := fun y hy hy1 => by
      dsimp only [hq, fq, shift]; split_ifs with hlt
      · rw [hsupp.1 y hy hlt.1 hy1, mul_zero]
      · rfl
    have hhq_s2 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.2 → hq y = 0 := fun y hy hy2 => by
      dsimp only [hq, fq, shift]; split_ifs with hlt
      · rw [hsupp.2 y hy hlt.2 hy2, mul_zero]
      · rfl
    have hcb := chessboard_exp_phi_unitCell k hm hlam hhq_m hM' hhq_bd hhq_s1 hhq_s2
    dsimp only [μ, torusMeasure]
    rw [← (measurePreserving_gffTranslate_phi4 (torusMass (2 ^ k) m) hLm hlamL (-a.1, -a.2)).lintegral_comp_emb
      (gffTranslateEquiv (-a.1, -a.2)).measurableEmbedding]
    refine (le_of_eq (lintegral_congr_ae (ae_phi4_of_ae_gff hLm hlamL ?_))).trans hcb
    have htr := wickSmearedLimit_comp_mp hLm (by omega : 1 ≤ 1) (gffTranslateEquiv (-a.1, -a.2))
      (measurePreserving_gffTranslate (torusMass (2 ^ k) m) hLm (-a.1, -a.2))
      ((measurable_torusEmbed (2 ^ k) (hfq_m q)).const_mul cL)
      (((measurable_torusEmbed (2 ^ k) (hfq_m q)).comp hshift_m).const_mul cL)
      (mul_nonneg hcL hM) (mul_nonneg hcL hM)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (hfq_bd q) y) hcL)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (hfq_bd q) _) hcL)
      (fun N ω => by
        have ht := wickSmeared_translate (torusMass (2 ^ k) m) N 1 (-a.1, -a.2)
          ((measurable_torusEmbed (2 ^ k) (hfq_m q)).const_mul cL) (mul_nonneg hcL hM)
          (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (hfq_bd q) y) hcL) ω
        have hfn : (fun x : ℝ × ℝ => cL * torusEmbed (2 ^ k) (fq q) (fractPt (x.1 - -a.1, x.2 - -a.2))) =
            fun y => cL * ((torusEmbed (2 ^ k) (fq q) ∘ shift) y) := by
          funext x; simp only [sub_neg_eq_add, Function.comp_apply, shift]
        exact ht.trans (by rw [hfn]))
    have hsm : wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 1) (hhq_m.const_mul cL) (mul_nonneg hcL hM')
        (fun y hy => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (hhq_bd y hy) hcL) =
        (Fintype.card Q : ℝ) • wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 1)
          (((measurable_torusEmbed (2 ^ k) (hfq_m q)).comp hshift_m).const_mul cL) (mul_nonneg hcL hM)
          (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (hfq_bd q) _) hcL) := by
      have h1 := wickSmearedLimit_const_mul hLm (by omega : 1 ≤ 1) (Fintype.card Q : ℝ)
        (((measurable_torusEmbed (2 ^ k) (hfq_m q)).comp hshift_m).const_mul cL) (mul_nonneg hcL hM)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (hfq_bd q) _) hcL)
      rw [← h1]
      exact wickSmearedLimit_ae_eq_of_ae_test hLm (by omega : 1 ≤ 1) _ _ _ _ _ _
        (openUnitSquare_ae_mem.mono fun y hy => by dsimp only [hq, Function.comp_apply]; rw [if_pos hy]; ring)
    filter_upwards [(measurePreserving_gffTranslate _ hLm (-a.1, -a.2)).quasiMeasurePreserving.ae (phiSmeared_ae_eq _ hLm _ _ _),
      htr, Lp.coeFn_smul (Fintype.card Q : ℝ) (wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 1)
        (((measurable_torusEmbed (2 ^ k) (hfq_m q)).comp hshift_m).const_mul cL) (mul_nonneg hcL hM)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (hfq_bd q) _) hcL)),
      phiSmeared_ae_eq (torusMass (2 ^ k) m) hLm (hhq_m.const_mul cL) (mul_nonneg hcL hM')
        (fun y hy => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (hhq_bd y hy) hcL)] with ω h1 h2 h3 h4
    change (wickSmearedLimit _ hLm _ _ _ _ : GFFSample → ℝ) (gffTranslate (-a.1, -a.2) ω) = _ at h2
    unfold phiTorus; rw [h1, h2, h4, hsm, h3, Pi.smul_apply, smul_eq_mul]
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (phiTorus k hm hf_meas hM hf_bd ω)) ∂μ ≤
      ENNReal.ofReal (Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((((2 * R) ^ 2 : ℝ) * M / m) ^ 2)) := by
    rw [lintegral_congr_ae (ae_torus_of_ae_gff hL hm hlam.le (hphi_sum.mono fun ω hω => by dsimp only at hω; rw [hω]))]
    refine (lintegral_exp_sum_le_avg fun q => measurable_phiTorus k hm (hfq_m q) hM (hfq_bd q)).trans ?_
    calc ((Fintype.card Q : ℝ≥0∞))⁻¹ * ∑ q : Q, ∫⁻ ω, ENNReal.ofReal (Real.exp ((Fintype.card Q : ℝ) * phiTorus k hm (hfq_m q) hM (hfq_bd q) ω)) ∂μ
        ≤ ((Fintype.card Q : ℝ≥0∞))⁻¹ * ∑ _q : Q, ENNReal.ofReal (Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((((2 * R) ^ 2 : ℝ) * M / m) ^ 2)) :=
          mul_le_mul' le_rfl (Finset.sum_le_sum fun q _ => hcell_bd q)
      _ = ENNReal.ofReal (Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((((2 * R) ^ 2 : ℝ) * M / m) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') (ENNReal.natCast_ne_top _), one_mul]
  have hint : Integrable (fun ω => Real.exp (phiTorus k hm hf_meas hM hf_bd ω)) μ := by
    refine ⟨(Real.continuous_exp.measurable.comp (measurable_phiTorus k hm hf_meas hM hf_bd)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_congr fun _ => Real.enorm_eq_ofReal (Real.exp_pos _).le]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)).mp hlint

/-- **Volume-Uniform Exponential `:φ³:`-Bound on `[-R, R]²`:**
for every `m > 0`, `lam > 0`, `β : ℝ`, `R ≥ 1`, `k` with `2 * R + 2 ≤ 2 ^ k`, and every bounded
measurable `g : ℝ × ℝ → ℝ` supported in `[-R, R)²` with `|g| ≤ M`,
`∫ exp(β * :φ³:_{T²_{2^k}}(g)) ∂torusMeasure ≤ neuExpBound m lam (β * (2R)² * M)` —
completely independent of `k`. -/
theorem torus_exp_cubic_uniform_le {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (β : ℝ)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ x, |g x| ≤ M)
    (hg_supp : ∀ x : ℝ × ℝ, (x.1 < -(R : ℝ) ∨ (R : ℝ) ≤ x.1 ∨ x.2 < -(R : ℝ) ∨ (R : ℝ) ≤ x.2) → g x = 0) :
    let hL : 0 < 2 ^ k := by positivity
    Integrable (fun ω => Real.exp (β * cubicTorus k hm hg_meas hM hg_bd ω)) (torusMeasure (2 ^ k) hL m hm lam hlam.le) ∧
      ∫ ω, Real.exp (β * cubicTorus k hm hg_meas hM hg_bd ω) ∂torusMeasure (2 ^ k) hL m hm lam hlam.le ≤
        neuExpBound m lam (β * ((2 * R) ^ 2 : ℝ) * M) := by
  intro hL
  have hLm : 0 < torusMass (2 ^ k) m := by unfold torusMass; positivity
  have hlamL : 0 ≤ torusCoupling (2 ^ k) lam := by unfold torusCoupling; positivity
  let μ := torusMeasure (2 ^ k) hL m hm lam hlam.le
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · have hg0 : g = fun _ => 0 := funext fun x => abs_nonpos_iff.mp (hg_bd x)
    have hzero : cubicTorus k hm hg_meas le_rfl hg_bd =ᵐ[gffMeasure (torusMass (2 ^ k) m) hLm] fun _ => 0 := by
      have hLp0 : wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 3)
          (measurable_torusEmbed (2 ^ k) hg_meas) le_rfl (fun y _ => abs_torusEmbed_le _ hg_bd y) = 0 := by
        have := wickSmearedLimit_const_mul hLm (by omega : 1 ≤ 3) 0 (measurable_torusEmbed (2 ^ k) hg_meas) le_rfl (fun y _ => abs_torusEmbed_le _ hg_bd y)
        rw [zero_smul] at this; rw [← this]
        exact wickSmearedLimit_ae_eq_of_ae_test hLm (by omega : 1 ≤ 3) _ _ _ _ _ _
          (Eventually.of_forall fun y => by simp [torusEmbed, hg0])
      filter_upwards [wickSmeared3LimitRep_ae_eq (torusMass (2 ^ k) m) hLm (measurable_torusEmbed (2 ^ k) hg_meas) le_rfl
        (fun y _ => abs_torusEmbed_le _ hg_bd y), Lp.coeFn_zero ℝ 2 (gffMeasure (torusMass (2 ^ k) m) hLm)] with ω h1 h0
      unfold cubicTorus; rw [h1, hLp0, h0, Pi.zero_apply, mul_zero]
    have hae1 : (fun ω => Real.exp (β * cubicTorus k hm hg_meas le_rfl hg_bd ω)) =ᵐ[μ] fun _ => (1 : ℝ) :=
      ae_torus_of_ae_gff hL hm hlam.le (hzero.mono fun ω hω => by simp [hω])
    have hint : Integrable (fun ω => Real.exp (β * cubicTorus k hm hg_meas le_rfl hg_bd ω)) μ :=
      (integrable_const (1 : ℝ)).congr hae1.symm
    refine ⟨hint, ?_⟩
    rw [integral_congr_ae hae1, integral_const, probReal_univ, one_smul, mul_zero]
    unfold neuExpBound nelsonExpBound
    exact le_add_of_le_of_nonneg (Real.one_le_exp (by have := neuLogConst_pos hm hlam 0; positivity))
      (tsum_nonneg fun _ => by positivity)
  · let Q : Type := Fin (2 * R) × Fin (2 * R)
    have : Nonempty Q := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    have hcard : Fintype.card Q = (2 * R) ^ 2 := by simp [Q, sq]
    have hcardR : (Fintype.card Q : ℝ) = ((2 * R) ^ 2 : ℝ) := by rw [hcard]; push_cast; rfl
    let gq : Q → ℝ × ℝ → ℝ := cellRestrict R g
    have hgq_m : ∀ q, Measurable (gq q) := measurable_cellRestrict R hg_meas
    have hgq_bd : ∀ q x, |gq q x| ≤ M := abs_cellRestrict_le R hMpos.le hg_bd
    have hcub_sum : (fun ω => β * cubicTorus k hm hg_meas hMpos.le hg_bd ω) =ᵐ[gffMeasure (torusMass (2 ^ k) m) hLm]
        fun ω => ∑ q : Q, β * cubicTorus k hm (hgq_m q) hMpos.le (hgq_bd q) ω := by
      have hLp := wickSmearedLimit_finset_sum_cell hLm (by omega : 1 ≤ 3) (2 ^ k) R 1 zero_le_one hg_meas hMpos.le hg_bd hg_supp
      have hLp' : wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 3)
          (measurable_torusEmbed (2 ^ k) hg_meas) hMpos.le (fun y _ => abs_torusEmbed_le _ hg_bd y) =
          ∑ q : Q, wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 3)
            (measurable_torusEmbed (2 ^ k) (hgq_m q)) hMpos.le (fun y _ => abs_torusEmbed_le _ (hgq_bd q) y) := by
        have heq1 := wickSmearedLimit_ae_eq_of_ae_test hLm (by omega : 1 ≤ 3)
          (measurable_torusEmbed (2 ^ k) hg_meas) ((measurable_torusEmbed (2 ^ k) hg_meas).const_mul 1) hMpos.le (mul_nonneg zero_le_one hMpos.le)
          (fun y _ => abs_torusEmbed_le _ hg_bd y)
          (fun y _ => by rw [abs_mul, abs_one]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ hg_bd y) zero_le_one)
          (Eventually.of_forall fun y => by simp)
        rw [heq1, hLp]; refine Finset.sum_congr rfl fun q _ => ?_
        exact wickSmearedLimit_ae_eq_of_ae_test hLm (by omega : 1 ≤ 3) _ _ _ _ _ _ (Eventually.of_forall fun y => by simp [gq])
      filter_upwards [wickSmeared3LimitRep_ae_eq (torusMass (2 ^ k) m) hLm (measurable_torusEmbed (2 ^ k) hg_meas) hMpos.le _,
        lp_coeFn_finset_sum Finset.univ (fun q : Q => wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 3)
          (measurable_torusEmbed (2 ^ k) (hgq_m q)) hMpos.le (fun y _ => abs_torusEmbed_le _ (hgq_bd q) y)),
        ae_all_iff.mpr fun q : Q => wickSmeared3LimitRep_ae_eq (torusMass (2 ^ k) m) hLm
          (measurable_torusEmbed (2 ^ k) (hgq_m q)) hMpos.le (fun y _ => abs_torusEmbed_le _ (hgq_bd q) y)] with ω h1 h2 h3
      unfold cubicTorus; rw [h1, hLp', h2, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [h3 q]
    have hcell_bd : ∀ q : Q, ∫⁻ ω, ENNReal.ofReal (Real.exp ((Fintype.card Q : ℝ) * (β * cubicTorus k hm (hgq_m q) hMpos.le (hgq_bd q) ω))) ∂μ ≤
        ENNReal.ofReal (neuExpBound m lam (β * ((2 * R) ^ 2 : ℝ) * M)) := fun q => by
      let a : ℝ × ℝ := (((q.1.1 : ℤ) - (R : ℤ) : ℝ) / ((2 ^ k : ℕ) : ℝ), ((q.2.1 : ℤ) - (R : ℤ) : ℝ) / ((2 ^ k : ℕ) : ℝ))
      let shift : ℝ × ℝ → ℝ × ℝ := fun y => fractPt (y.1 + a.1, y.2 + a.2)
      have hshift_m : Measurable shift := measurable_fractPt.comp ((measurable_fst.add measurable_const).prodMk (measurable_snd.add measurable_const))
      let hq : ℝ × ℝ → ℝ := fun y => if y.1 < 1 ∧ y.2 < 1 then M⁻¹ * torusEmbed (2 ^ k) (gq q) (shift y) else 0
      have hhq_m : Measurable hq := Measurable.ite ((measurableSet_Iio.preimage measurable_fst).inter (measurableSet_Iio.preimage measurable_snd))
        (((measurable_torusEmbed (2 ^ k) (hgq_m q)).comp hshift_m).const_mul _) measurable_const
      have hhq_bd : ∀ y ∈ unitSquare, |hq y| ≤ 1 := fun y _ => by
        dsimp only [hq]; split_ifs
        · rw [abs_mul, abs_of_pos (inv_pos.mpr hMpos)]
          exact (mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (hgq_bd q) _) (inv_pos.mpr hMpos).le).trans (by rw [inv_mul_cancel₀ hMpos.ne'])
        · simp
      have hsupp := torusEmbed_cellRestrict_shift (2 ^ k) R hk q g
      have hhq_s1 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.1 → hq y = 0 := fun y hy hy1 => by
        dsimp only [hq, gq, shift]; split_ifs with hlt
        · rw [hsupp.1 y hy hlt.1 hy1, mul_zero]
        · rfl
      have hhq_s2 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.2 → hq y = 0 := fun y hy hy2 => by
        dsimp only [hq, gq, shift]; split_ifs with hlt
        · rw [hsupp.2 y hy hlt.2 hy2, mul_zero]
        · rfl
      have hcb := chessboard_exp_cubic_unitCell k hm hlam (β * ((2 * R) ^ 2 : ℝ) * M) hhq_m hhq_bd hhq_s1 hhq_s2
      dsimp only [μ, torusMeasure]
      rw [← (measurePreserving_gffTranslate_phi4 (torusMass (2 ^ k) m) hLm hlamL (-a.1, -a.2)).lintegral_comp_emb
        (gffTranslateEquiv (-a.1, -a.2)).measurableEmbedding]
      refine (le_of_eq (lintegral_congr_ae (ae_phi4_of_ae_gff hLm hlamL ?_))).trans hcb
      have htr := wickSmearedLimit_comp_mp hLm (by omega : 1 ≤ 3) (gffTranslateEquiv (-a.1, -a.2))
        (measurePreserving_gffTranslate (torusMass (2 ^ k) m) hLm (-a.1, -a.2))
        (measurable_torusEmbed (2 ^ k) (hgq_m q)) ((measurable_torusEmbed (2 ^ k) (hgq_m q)).comp hshift_m)
        hMpos.le hMpos.le (fun y _ => abs_torusEmbed_le _ (hgq_bd q) y) (fun y _ => abs_torusEmbed_le _ (hgq_bd q) _)
        (fun N ω => by
          have ht := wickSmeared_translate (torusMass (2 ^ k) m) N 3 (-a.1, -a.2)
            (measurable_torusEmbed (2 ^ k) (hgq_m q)) hMpos.le (fun y _ => abs_torusEmbed_le _ (hgq_bd q) y) ω
          have hfn : (fun x : ℝ × ℝ => torusEmbed (2 ^ k) (gq q) (fractPt (x.1 - -a.1, x.2 - -a.2))) =
              (torusEmbed (2 ^ k) (gq q) ∘ shift) := by funext x; simp only [sub_neg_eq_add, Function.comp_apply, shift]
          exact ht.trans (by rw [hfn]))
      have hsm : wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 3) hhq_m zero_le_one hhq_bd =
          M⁻¹ • wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 3)
            ((measurable_torusEmbed (2 ^ k) (hgq_m q)).comp hshift_m) hMpos.le (fun y _ => abs_torusEmbed_le _ (hgq_bd q) _) := by
        have h1 := wickSmearedLimit_const_mul hLm (by omega : 1 ≤ 3) M⁻¹
          ((measurable_torusEmbed (2 ^ k) (hgq_m q)).comp hshift_m) hMpos.le (fun y _ => abs_torusEmbed_le _ (hgq_bd q) _)
        rw [← h1]
        exact wickSmearedLimit_ae_eq_of_ae_test hLm (by omega : 1 ≤ 3) _ _ _ _ _ _
          (openUnitSquare_ae_mem.mono fun y hy => by dsimp only [hq]; rw [if_pos hy]; rfl)
      filter_upwards [(measurePreserving_gffTranslate _ hLm (-a.1, -a.2)).quasiMeasurePreserving.ae
          (wickSmeared3LimitRep_ae_eq (torusMass (2 ^ k) m) hLm (measurable_torusEmbed (2 ^ k) (hgq_m q)) hMpos.le
            (fun y _ => abs_torusEmbed_le _ (hgq_bd q) y)),
        htr, Lp.coeFn_smul M⁻¹ (wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 3)
          ((measurable_torusEmbed (2 ^ k) (hgq_m q)).comp hshift_m) hMpos.le (fun y _ => abs_torusEmbed_le _ (hgq_bd q) _)),
        wickSmeared3LimitRep_ae_eq (torusMass (2 ^ k) m) hLm hhq_m zero_le_one hhq_bd] with ω h1 h2 h3 h4
      change (wickSmearedLimit _ hLm _ _ _ _ : GFFSample → ℝ) (gffTranslate (-a.1, -a.2) ω) = _ at h2
      unfold cubicTorus; rw [h1, h2, h4, hsm, h3, Pi.smul_apply, smul_eq_mul, hcardR]
      congr 2; field_simp [hMpos.ne']
    have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (β * cubicTorus k hm hg_meas hMpos.le hg_bd ω)) ∂μ ≤
        ENNReal.ofReal (neuExpBound m lam (β * ((2 * R) ^ 2 : ℝ) * M)) := by
      rw [lintegral_congr_ae (ae_torus_of_ae_gff hL hm hlam.le (hcub_sum.mono fun ω hω => by dsimp only at hω; rw [hω]))]
      refine (lintegral_exp_sum_le_avg fun q => (measurable_cubicTorus k hm (hgq_m q) hMpos.le (hgq_bd q)).const_mul β).trans ?_
      calc ((Fintype.card Q : ℝ≥0∞))⁻¹ * ∑ q : Q, ∫⁻ ω, ENNReal.ofReal (Real.exp ((Fintype.card Q : ℝ) * (β * cubicTorus k hm (hgq_m q) hMpos.le (hgq_bd q) ω))) ∂μ
          ≤ ((Fintype.card Q : ℝ≥0∞))⁻¹ * ∑ _q : Q, ENNReal.ofReal (neuExpBound m lam (β * ((2 * R) ^ 2 : ℝ) * M)) :=
            mul_le_mul' le_rfl (Finset.sum_le_sum fun q _ => hcell_bd q)
        _ = ENNReal.ofReal (neuExpBound m lam (β * ((2 * R) ^ 2 : ℝ) * M)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') (ENNReal.natCast_ne_top _), one_mul]
    have hint : Integrable (fun ω => Real.exp (β * cubicTorus k hm hg_meas hMpos.le hg_bd ω)) μ := by
      refine ⟨(Real.continuous_exp.measurable.comp ((measurable_cubicTorus k hm hg_meas hMpos.le hg_bd).const_mul β)).aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      rw [lintegral_congr fun _ => Real.enorm_eq_ofReal (Real.exp_pos _).le]
      exact hlint.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hint, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff (neuExpBound_pos m lam _).le).mp hlint

end

end EverythingIsALie.Bridge.Phi42D
