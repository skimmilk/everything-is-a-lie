/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.QuadPosTime
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.ChessboardBound

/-!
# Reflected Chessboard Tiles, Product Closure, and Truncated Even Wick Powers

Provides the geometric and positive-time building blocks for the 2D Fröhlich–Simon product
chessboard inequality:

1. **Product Closure & Unified Positive-Time Membership (`inPosTimeL2Closure_finset_prod_bdd`,
   `wickSmeared_posTime_inPosTimeL2Closure`, `wickLimitRep`):** finite products of bounded
   positive-time observables and smeared Wick powers of degree `n ∈ {1, 2, 3}` supported in
   `[0, 1/2] × [0, 1]` belong to `InPosTimeL2Closure`.
2. **Reflected Chessboard Tiles (`chessCoord`, `chessTile`, `chessTile_support_innerHalf`,
   `chessTile_eq_translate_of_symm`):** explicit `2^k × 2^k` reflected-tile family on `[0, 1]²`,
   inner-half support preservation, exact translate collapse under reflection symmetry, and
   1D axis-1 reflection compatibility (`reflectAcrossAxis1`, `tileAxis1`).
3. **Truncated Even Powers & Bounded OS Cauchy–Schwarz (`truncPow`, `truncPow_lipschitz`,
   `inPosTimeL2Closure_truncPow`, `integral_sq_le_os_cauchy_schwarz_bdd`).**
-/

namespace SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.LatticeGauge

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Product Closure, Unified Positive-Time Membership, and Canonical Representatives -/

/-- Finite products of bounded observables in `InPosTimeL2Closure m hm` lie in
`InPosTimeL2Closure m hm`. -/
theorem inPosTimeL2Closure_finset_prod_bdd (m : ℝ) (hm : 0 < m) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (F : ι → GFFSample → ℝ) (B : ι → ℝ)
    (hF : ∀ i ∈ s, InPosTimeL2Closure m hm (F i))
    (hB : ∀ i ∈ s, ∀ ω, |F i ω| ≤ B i) :
    InPosTimeL2Closure m hm (fun ω => ∏ i ∈ s, F i ω) := by
  induction s using Finset.induction_on with
  | empty => simpa using inPosTimeL2Closure_of_trig m hm (isPosTimeTrig_const m hm 1)
  | insert a s ha ih =>
    have hprod := inPosTimeL2Closure_mul_bdd m hm
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)) (fun i hi => hB i (Finset.mem_insert_of_mem hi)))
      (hF a (Finset.mem_insert_self a s)) (hB a (Finset.mem_insert_self a s))
    exact inPosTimeL2Closure_of_ae_eq m hm
      (Eventually.of_forall fun ω => by dsimp only; rw [Finset.prod_insert ha, mul_comm]) hprod

/-- Any representative of `wickSmearedLimit` of degree `n ∈ {1, 2, 3}` with bounded measurable
test function `g` supported in `[0, 1/2] × [0, 1]` lies in `InPosTimeL2Closure m hm`. -/
theorem wickSmeared_posTime_inPosTimeL2Closure (m : ℝ) (hm : 0 < m) {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ M)
    (hg_supp : ∀ y ∈ unitSquare, 1 / 2 < y.1 → g y = 0)
    {W : GFFSample → ℝ}
    (hW_ae : W =ᵐ[gffMeasure m hm] (wickSmearedLimit m hm hn1 hg_meas hM hg_bd : GFFSample → ℝ)) :
    InPosTimeL2Closure m hm W := by
  interval_cases n
  · let pt : PosTimeTest := ⟨g, hg_meas, M, hM, hg_bd, hg_supp⟩
    have hphi : InPosTimeL2Closure m hm (phiSmearedPos m hm pt) := by
      simpa [pow_one] using inPosTimeL2Closure_phiSmearedPos_pow m hm pt 1
    exact inPosTimeL2Closure_of_ae_eq m hm ((phiSmeared_ae_eq m hm hg_meas hM hg_bd).trans hW_ae.symm) hphi
  · exact wickSmeared2_posTime_inPosTimeL2Closure m hm hg_meas hM hg_bd hg_supp hW_ae
  · exact inPosTimeL2Closure_of_ae_eq m hm ((wickSmeared3LimitRep_ae_eq m hm hg_meas hM hg_bd).trans hW_ae.symm)
      (wickSmeared3_posTime_inPosTimeL2Closure m hm hg_meas hM hg_bd hg_supp)

/-- Canonical measurable representative of `wickSmearedLimit` of any degree `n ≥ 1`. -/
def wickLimitRep (m : ℝ) (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ M) :
    GFFSample → ℝ :=
  (Lp.aestronglyMeasurable (wickSmearedLimit m hm hn hg_meas hM hg_bd)).mk _

theorem measurable_wickLimitRep (m : ℝ) (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ M) :
    Measurable (wickLimitRep m hm hn hg_meas hM hg_bd) :=
  (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable

theorem wickLimitRep_ae_eq (m : ℝ) (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ M) :
    wickLimitRep m hm hn hg_meas hM hg_bd =ᵐ[gffMeasure m hm]
      (wickSmearedLimit m hm hn hg_meas hM hg_bd : GFFSample → ℝ) :=
  (Lp.aestronglyMeasurable _).ae_eq_mk.symm

/-! ### 2. Reflected Chessboard Tile Family `chessTile` -/

/-- One-dimensional chessboard coordinate map on cell `[i * w, (i + 1) * w]`:
unshifted `t - i * w` on even cells and reflected `(i + 1) * w - t` on odd cells. -/
def chessCoord (w : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  if i % 2 = 0 then t - (i : ℝ) * w else ((i : ℝ) + 1) * w - t

/-- The `(i, j)`-th reflected chessboard tile on `[0, 1]²` for grid size `2^k`, obtained by
`k` horizontal and `k` vertical reflection doublings from `h` supported on `[0, 2^{-k}]²`. -/
def chessTile (k : ℕ) (h : ℝ × ℝ → ℝ) (i j : Fin (2 ^ k)) (y : ℝ × ℝ) : ℝ :=
  let w : ℝ := ((2 ^ k : ℕ) : ℝ)⁻¹
  if (i.1 : ℝ) * w ≤ y.1 ∧ y.1 ≤ ((i.1 : ℝ) + 1) * w ∧
     (j.1 : ℝ) * w ≤ y.2 ∧ y.2 ≤ ((j.1 : ℝ) + 1) * w then
    h (chessCoord w i.1 y.1, chessCoord w j.1 y.2)
  else 0

theorem measurable_chessCoord (w : ℝ) (i : ℕ) : Measurable (chessCoord w i) := by
  unfold chessCoord; split_ifs
  · exact measurable_id.sub measurable_const
  · exact measurable_const.sub measurable_id

theorem measurable_chessTile (k : ℕ) {h : ℝ × ℝ → ℝ} (hh : Measurable h) (i j : Fin (2 ^ k)) :
    Measurable (chessTile k h i j) := by
  unfold chessTile
  have hcond : MeasurableSet {y : ℝ × ℝ | (i.1 : ℝ) * ((2 ^ k : ℕ) : ℝ)⁻¹ ≤ y.1 ∧
      y.1 ≤ ((i.1 : ℝ) + 1) * ((2 ^ k : ℕ) : ℝ)⁻¹ ∧
      (j.1 : ℝ) * ((2 ^ k : ℕ) : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((j.1 : ℝ) + 1) * ((2 ^ k : ℕ) : ℝ)⁻¹} :=
    (measurableSet_Ici.preimage measurable_fst).inter
      ((measurableSet_Iic.preimage measurable_fst).inter
        ((measurableSet_Ici.preimage measurable_snd).inter (measurableSet_Iic.preimage measurable_snd)))
  exact Measurable.ite hcond
    (hh.comp (((measurable_chessCoord _ i.1).comp measurable_fst).prodMk
      ((measurable_chessCoord _ j.1).comp measurable_snd)))
    measurable_const

theorem chessCoord_mem_Icc (w : ℝ) (i : ℕ) {t : ℝ}
    (ht1 : (i : ℝ) * w ≤ t) (ht2 : t ≤ ((i : ℝ) + 1) * w) :
    0 ≤ chessCoord w i t ∧ chessCoord w i t ≤ w := by
  unfold chessCoord; split_ifs <;> constructor <;> linarith

theorem abs_chessTile_le (k : ℕ) {h : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M) (i j : Fin (2 ^ k)) (y : ℝ × ℝ) :
    |chessTile k h i j y| ≤ M := by
  unfold chessTile; dsimp only; split_ifs with hc
  · have hw1 : ((2 ^ k : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow)
    have h1 := chessCoord_mem_Icc ((2 ^ k : ℕ) : ℝ)⁻¹ i.1 hc.1 hc.2.1
    have h2 := chessCoord_mem_Icc ((2 ^ k : ℕ) : ℝ)⁻¹ j.1 hc.2.2.1 hc.2.2.2
    exact hh_bd _ ⟨⟨h1.1, h1.2.trans hw1⟩, ⟨h2.1, h2.2.trans hw1⟩⟩
  · simpa using hM

theorem chessTile_zero_zero_eq (k : ℕ) {h : ℝ × ℝ → ℝ}
    (hh_s1 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.1 → h y = 0)
    (hh_s2 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.2 → h y = 0)
    {y : ℝ × ℝ} (hy : y ∈ unitSquare) :
    chessTile k h ⟨0, by positivity⟩ ⟨0, by positivity⟩ y = h y := by
  unfold chessTile chessCoord; dsimp only
  simp only [Nat.cast_zero, zero_mul, zero_add, one_mul, Nat.zero_mod, ↓reduceIte, sub_zero]
  split_ifs with hc
  · rfl
  · by_cases h1 : ((2 ^ k : ℕ) : ℝ)⁻¹ < y.1
    · exact (hh_s1 y hy h1).symm
    · have h2 : ((2 ^ k : ℕ) : ℝ)⁻¹ < y.2 := by
        by_contra hle; push Not at h1 hle; exact hc ⟨hy.1.1, h1, hy.2.1, hle⟩
      exact (hh_s2 y hy h2).symm

theorem wickSmearedLimit_chessTile_zero_zero (k : ℕ) {m : ℝ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    {h : ℝ × ℝ → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M)
    (hh_s1 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.1 → h y = 0)
    (hh_s2 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.2 → h y = 0) :
    wickSmearedLimit m hm hn (measurable_chessTile k hh_meas ⟨0, by positivity⟩ ⟨0, by positivity⟩) hM
      (fun y _ => abs_chessTile_le k hM hh_bd ⟨0, by positivity⟩ ⟨0, by positivity⟩ y) =
      wickSmearedLimit m hm hn hh_meas hM hh_bd :=
  wickSmearedLimit_ae_eq_of_ae_test hm hn _ hh_meas hM hM _ hh_bd
    ((ae_restrict_mem measurableSet_unitSquare).mono fun _ hy => chessTile_zero_zero_eq k hh_s1 hh_s2 hy)

theorem chessTile_swap (k : ℕ) (h : ℝ × ℝ → ℝ) (i j : Fin (2 ^ k)) (y : ℝ × ℝ) :
    chessTile k h i j (y.2, y.1) = chessTile k (fun z => h (z.2, z.1)) j i y := by
  unfold chessTile; dsimp only
  by_cases h1 : (i.1 : ℝ) * ((2 ^ k : ℕ) : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((i.1 : ℝ) + 1) * ((2 ^ k : ℕ) : ℝ)⁻¹ ∧
      (j.1 : ℝ) * ((2 ^ k : ℕ) : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((j.1 : ℝ) + 1) * ((2 ^ k : ℕ) : ℝ)⁻¹
  · rw [if_pos h1, if_pos ⟨h1.2.2.1, h1.2.2.2, h1.1, h1.2.1⟩]
  · rw [if_neg h1, if_neg fun h2 => h1 ⟨h2.2.2.1, h2.2.2.2, h2.1, h2.2.1⟩]

/-- If `h` is supported in the inner half `[1 / (4 * 2^k), 3 / (4 * 2^k)]²`, then
`chessTile k h i j` is supported in
`[(i + 1/4) / 2^k, (i + 3/4) / 2^k] × [(j + 1/4) / 2^k, (j + 3/4) / 2^k]`. -/
theorem chessTile_support_innerHalf (k : ℕ) {h : ℝ × ℝ → ℝ}
    (hh_supp : ∀ x ∈ unitSquare,
      ¬ (1 / (4 * ((2 ^ k : ℕ) : ℝ)) ≤ x.1 ∧ x.1 ≤ 3 / (4 * ((2 ^ k : ℕ) : ℝ)) ∧
         1 / (4 * ((2 ^ k : ℕ) : ℝ)) ≤ x.2 ∧ x.2 ≤ 3 / (4 * ((2 ^ k : ℕ) : ℝ))) → h x = 0)
    (i j : Fin (2 ^ k)) (y : ℝ × ℝ)
    (hy : ¬ (((i.1 : ℝ) + 1 / 4) / ((2 ^ k : ℕ) : ℝ) ≤ y.1 ∧ y.1 ≤ ((i.1 : ℝ) + 3 / 4) / ((2 ^ k : ℕ) : ℝ) ∧
             ((j.1 : ℝ) + 1 / 4) / ((2 ^ k : ℕ) : ℝ) ≤ y.2 ∧ y.2 ≤ ((j.1 : ℝ) + 3 / 4) / ((2 ^ k : ℕ) : ℝ))) :
    chessTile k h i j y = 0 := by
  unfold chessTile; dsimp only; split_ifs with hc
  · have hLpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hLne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := hLpos.ne'
    have hw1 : ((2 ^ k : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow)
    have h1 := chessCoord_mem_Icc ((2 ^ k : ℕ) : ℝ)⁻¹ i.1 hc.1 hc.2.1
    have h2 := chessCoord_mem_Icc ((2 ^ k : ℕ) : ℝ)⁻¹ j.1 hc.2.2.1 hc.2.2.2
    refine hh_supp _ ⟨⟨h1.1, h1.2.trans hw1⟩, ⟨h2.1, h2.2.trans hw1⟩⟩ fun hin => hy ?_
    have hax : ∀ (r : ℕ) (t : ℝ),
        1 / (4 * ((2 ^ k : ℕ) : ℝ)) ≤ chessCoord ((2 ^ k : ℕ) : ℝ)⁻¹ r t ∧
        chessCoord ((2 ^ k : ℕ) : ℝ)⁻¹ r t ≤ 3 / (4 * ((2 ^ k : ℕ) : ℝ)) →
        ((r : ℝ) + 1 / 4) / ((2 ^ k : ℕ) : ℝ) ≤ t ∧ t ≤ ((r : ℝ) + 3 / 4) / ((2 ^ k : ℕ) : ℝ) := fun r t hr => by
      have ha1 := mul_le_mul_of_nonneg_right hr.1 hLpos.le
      have ha2 := mul_le_mul_of_nonneg_right hr.2 hLpos.le
      unfold chessCoord at ha1 ha2; split_ifs at ha1 ha2
      · rw [div_le_iff₀ hLpos, le_div_iff₀ hLpos]; field_simp [hLne] at ha1 ha2 ⊢; exact ⟨by linarith, by linarith⟩
      · rw [div_le_iff₀ hLpos, le_div_iff₀ hLpos]; field_simp [hLne] at ha1 ha2 ⊢; exact ⟨by linarith, by linarith⟩
    have hx := hax i.1 y.1 ⟨hin.1, hin.2.1⟩
    have hy' := hax j.1 y.2 ⟨hin.2.2.1, hin.2.2.2⟩
    exact ⟨hx.1, hx.2, hy'.1, hy'.2⟩
  · rfl

/-- If `h` is symmetric under both reflections on `[0, 2^{-k}]²`, then every `chessTile k h i j`
is an exact translate of `h` on `[i / 2^k, (i + 1) / 2^k] × [j / 2^k, (j + 1) / 2^k]`. -/
theorem chessTile_eq_translate_of_symm (k : ℕ) {h : ℝ × ℝ → ℝ}
    (hsym1 : ∀ x : ℝ × ℝ, 0 ≤ x.1 → x.1 ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ → 0 ≤ x.2 → x.2 ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ →
      h (((2 ^ k : ℕ) : ℝ)⁻¹ - x.1, x.2) = h x)
    (hsym2 : ∀ x : ℝ × ℝ, 0 ≤ x.1 → x.1 ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ → 0 ≤ x.2 → x.2 ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ →
      h (x.1, ((2 ^ k : ℕ) : ℝ)⁻¹ - x.2) = h x)
    (i j : Fin (2 ^ k)) (y : ℝ × ℝ) :
    chessTile k h i j y =
      if (i.1 : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ y.1 ∧ y.1 ≤ ((i.1 : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) ∧
         (j.1 : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ y.2 ∧ y.2 ≤ ((j.1 : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) then
        h (y.1 - (i.1 : ℝ) / ((2 ^ k : ℕ) : ℝ), y.2 - (j.1 : ℝ) / ((2 ^ k : ℕ) : ℝ))
      else 0 := by
  unfold chessTile; simp only [div_eq_mul_inv]
  split_ifs with hc
  · set w : ℝ := ((2 ^ k : ℕ) : ℝ)⁻¹
    set u : ℝ := y.1 - (i.1 : ℝ) * w
    set v : ℝ := y.2 - (j.1 : ℝ) * w
    have hu0 : 0 ≤ u := by dsimp [u]; linarith [hc.1]
    have huw : u ≤ w := by dsimp [u]; linarith [hc.2.1]
    have hv0 : 0 ≤ v := by dsimp [v]; linarith [hc.2.2.1]
    have hvw : v ≤ w := by dsimp [v]; linarith [hc.2.2.2]
    have h1 : ∀ z : ℝ, 0 ≤ z → z ≤ w → h (chessCoord w i.1 y.1, z) = h (u, z) := fun z hz0 hzw => by
      unfold chessCoord; split_ifs
      · rfl
      · rw [show ((i.1 : ℝ) + 1) * w - y.1 = w - u by dsimp [u]; ring]
        exact hsym1 (u, z) hu0 huw hz0 hzw
    have h2 : h (u, chessCoord w j.1 y.2) = h (u, v) := by
      unfold chessCoord; split_ifs
      · rfl
      · rw [show ((j.1 : ℝ) + 1) * w - y.2 = w - v by dsimp [v]; ring]
        exact hsym2 (u, v) hu0 huw hv0 hvw
    have hv_mem := chessCoord_mem_Icc w j.1 hc.2.2.1 hc.2.2.2
    exact (h1 _ hv_mem.1 hv_mem.2).trans h2
  · rfl

/-! ### 3. Axis-1 Reflection and 1D Chessboard Tiles -/

/-- Reflects a function supported in `[0, W] × [0, 1]` across `x₁ = W` onto `[W, 2W] × [0, 1]`. -/
def reflectAcrossAxis1 (W : ℝ) (f : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  if W ≤ y.1 ∧ y.1 ≤ 2 * W then f (2 * W - y.1, y.2) else 0

theorem measurable_reflectAcrossAxis1 (W : ℝ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Measurable (reflectAcrossAxis1 W f) :=
  Measurable.ite ((measurableSet_Ici.preimage measurable_fst).inter (measurableSet_Iic.preimage measurable_fst))
    (hf.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)) measurable_const

theorem abs_reflectAcrossAxis1_le {W : ℝ} (hW2 : W ≤ 1 / 2) {f : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ y ∈ unitSquare, |f y| ≤ M) (y : ℝ × ℝ) (hy : y ∈ unitSquare) :
    |reflectAcrossAxis1 W f y| ≤ M := by
  unfold reflectAcrossAxis1; split_ifs with hc
  · exact hf_bd _ ⟨⟨by linarith [hc.2], by linarith [hc.1]⟩, hy.2⟩
  · simpa using hM

/-- One-dimensional chessboard tile along axis 1 on strip `[i / 2^k, (i + 1) / 2^k] × [0, 1]`. -/
def tileAxis1 (k : ℕ) (f : ℝ × ℝ → ℝ) (i : ℕ) (y : ℝ × ℝ) : ℝ :=
  let w : ℝ := ((2 ^ k : ℕ) : ℝ)⁻¹
  if (i : ℝ) * w ≤ y.1 ∧ y.1 ≤ ((i : ℝ) + 1) * w then f (chessCoord w i y.1, y.2) else 0

theorem measurable_tileAxis1 (k : ℕ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) (i : ℕ) :
    Measurable (tileAxis1 k f i) :=
  Measurable.ite ((measurableSet_Ici.preimage measurable_fst).inter (measurableSet_Iic.preimage measurable_fst))
    (hf.comp (((measurable_chessCoord _ i).comp measurable_fst).prodMk measurable_snd)) measurable_const

theorem abs_tileAxis1_le (k : ℕ) {f : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ y ∈ unitSquare, |f y| ≤ M) (i : ℕ) (y : ℝ × ℝ) (hy : y ∈ unitSquare) :
    |tileAxis1 k f i y| ≤ M := by
  unfold tileAxis1; dsimp only; split_ifs with hc
  · have hw1 : ((2 ^ k : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow)
    have h1 := chessCoord_mem_Icc ((2 ^ k : ℕ) : ℝ)⁻¹ i hc.1 hc.2
    exact hf_bd _ ⟨⟨h1.1, h1.2.trans hw1⟩, hy.2⟩
  · simpa using hM

theorem reflectAcrossAxis1_tileAxis1 (k s : ℕ) (f : ℝ × ℝ → ℝ) {i : ℕ} (hi : i < 2 ^ s) (y : ℝ × ℝ) :
    reflectAcrossAxis1 (((2 ^ s : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ)⁻¹) (tileAxis1 k f i) y =
      tileAxis1 k f (2 ^ (s + 1) - 1 - i) y := by
  set w : ℝ := ((2 ^ k : ℕ) : ℝ)⁻¹
  set W : ℝ := ((2 ^ s : ℕ) : ℝ) * w
  set j : ℕ := 2 ^ (s + 1) - 1 - i
  have hj_eq : (i : ℝ) + (j : ℝ) + 1 = 2 * ((2 ^ s : ℕ) : ℝ) := by
    have hnat : i + j + 1 = 2 * 2 ^ s := by dsimp [j]; rw [pow_succ']; omega
    exact_mod_cast hnat
  have h2W : 2 * W = ((i : ℝ) + (j : ℝ) + 1) * w := by dsimp [W]; rw [hj_eq]; ring
  have hw_pos : 0 < w := by positivity
  have hj_lo : W ≤ (j : ℝ) * w := by
    dsimp [W]; refine mul_le_mul_of_nonneg_right ?_ hw_pos.le
    have : 2 ^ s ≤ j := by dsimp [j]; rw [pow_succ']; omega
    exact_mod_cast this
  have hj_hi : ((j : ℝ) + 1) * w ≤ 2 * W := by
    rw [h2W]; refine mul_le_mul_of_nonneg_right ?_ hw_pos.le; linarith [Nat.cast_nonneg (α := ℝ) i]
  unfold reflectAcrossAxis1 tileAxis1; dsimp only
  by_cases h3 : (j : ℝ) * w ≤ y.1 ∧ y.1 ≤ ((j : ℝ) + 1) * w
  · have h1 : W ≤ y.1 ∧ y.1 ≤ 2 * W := ⟨hj_lo.trans h3.1, h3.2.trans hj_hi⟩
    have h2 : (i : ℝ) * w ≤ 2 * W - y.1 ∧ 2 * W - y.1 ≤ ((i : ℝ) + 1) * w := ⟨by linarith [h3.2, h2W], by linarith [h3.1, h2W]⟩
    rw [if_pos h1, if_pos h2, if_pos h3]
    congr 1; refine Prod.ext ?_ rfl
    have hpar : (i % 2 = 0) ↔ ¬ (j % 2 = 0) := by
      have hsum : i + j = 2 * 2 ^ s - 1 := by dsimp [j]; rw [pow_succ']; omega
      have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      omega
    unfold chessCoord
    by_cases hp : i % 2 = 0
    · rw [if_pos hp, if_neg (hpar.mp hp), h2W]; ring
    · rw [if_neg hp, if_pos (not_not.mp (mt hpar.mpr hp)), h2W]; ring
  · rw [if_neg h3]
    by_cases h1 : W ≤ y.1 ∧ y.1 ≤ 2 * W
    · rw [if_pos h1, if_neg fun h2 => h3 ⟨by linarith [h2.2, h2W], by linarith [h2.1, h2W]⟩]
    · rw [if_neg h1]

/-! ### 4. Truncated Even Powers and Bounded OS Cauchy–Schwarz -/

/-- Bounded non-negative truncation `min ((c * t)^(2*p)) R` of an even power. -/
def truncPow (c : ℝ) (p R : ℕ) (t : ℝ) : ℝ := min ((c * t) ^ (2 * p)) (R : ℝ)

theorem truncPow_nonneg (c : ℝ) (p R : ℕ) (t : ℝ) : 0 ≤ truncPow c p R t :=
  le_min ((even_two_mul p).pow_nonneg _) (Nat.cast_nonneg R)

theorem abs_truncPow_le (c : ℝ) (p R : ℕ) (t : ℝ) : |truncPow c p R t| ≤ (R : ℝ) := by
  rw [abs_of_nonneg (truncPow_nonneg c p R t)]; exact min_le_right _ _

theorem truncPow_lipschitz (c : ℝ) {p : ℕ} (hp : 1 ≤ p) (R : ℕ) (x y : ℝ) :
    |truncPow c p R x - truncPow c p R y| ≤
      |c| * ((2 * p : ℕ) : ℝ) * ((R : ℝ) + 1) ^ (2 * p - 1) * |x - y| := by
  let K : ℝ := (R : ℝ) + 1
  have hK1 : 1 ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) R]
  have hK0 : 0 ≤ K := by linarith
  let cl : ℝ → ℝ := fun u => max (-K) (min u K)
  have hcl_bd : ∀ u : ℝ, |cl u| ≤ K := fun u => abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hcl_eq : ∀ u : ℝ, min (u ^ (2 * p)) (R : ℝ) = min ((cl u) ^ (2 * p)) (R : ℝ) := fun u => by
    have hKpow : (R : ℝ) ≤ K ^ (2 * p) :=
      (by dsimp [K]; linarith : (R : ℝ) ≤ K).trans (le_self_pow₀ hK1 (by omega))
    by_cases h1 : u < -K
    · have hcl_u : cl u = -K := by dsimp [cl]; rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      have hneg : K ^ (2 * p) ≤ u ^ (2 * p) := by
        rw [← (even_two_mul p).neg_pow u]
        exact pow_le_pow_left₀ hK0 (by linarith) (2 * p)
      rw [hcl_u, (even_two_mul p).neg_pow K, min_eq_right (hKpow.trans hneg), min_eq_right hKpow]
    · by_cases h2 : K < u
      · have hcl_u : cl u = K := by dsimp [cl]; rw [min_eq_right h2.le, max_eq_right (by linarith)]
        rw [hcl_u, min_eq_right (hKpow.trans (pow_le_pow_left₀ hK0 h2.le (2 * p))), min_eq_right hKpow]
      · push Not at h1 h2
        have hcl_u : cl u = u := by dsimp [cl]; rw [min_eq_left h2, max_eq_right h1]
        rw [hcl_u]
  have hmin_lip : ∀ a b t : ℝ, |min a t - min b t| ≤ |a - b| := fun a b t => by
    have h1 : ∀ u v : ℝ, min u t - min v t ≤ |u - v| := fun u v => by
      simp only [min_def]; split_ifs <;> linarith [le_abs_self (u - v), abs_nonneg (u - v)]
    exact abs_le.mpr ⟨by linarith [h1 b a, abs_sub_comm b a], h1 a b⟩
  have hmax_lip : ∀ a b t : ℝ, |max t a - max t b| ≤ |a - b| := fun a b t => by
    have h1 : ∀ u v : ℝ, max t u - max t v ≤ |u - v| := fun u v => by
      simp only [max_def]; split_ifs <;> linarith [le_abs_self (u - v), abs_nonneg (u - v)]
    exact abs_le.mpr ⟨by linarith [h1 b a, abs_sub_comm b a], h1 a b⟩
  have hpow_lip : ∀ a b : ℝ, |a| ≤ K → |b| ≤ K → |a ^ (2 * p) - b ^ (2 * p)| ≤ ((2 * p : ℕ) : ℝ) * K ^ (2 * p - 1) * |a - b| := fun a b ha hb => by
    have hfac : a ^ (2 * p) - b ^ (2 * p) = (∑ j ∈ Finset.range (2 * p), a ^ j * b ^ (2 * p - 1 - j)) * (a - b) :=
      (geom_sum₂_mul a b (2 * p)).symm
    rw [hfac, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |∑ j ∈ Finset.range (2 * p), a ^ j * b ^ (2 * p - 1 - j)|
        ≤ ∑ j ∈ Finset.range (2 * p), |a ^ j * b ^ (2 * p - 1 - j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (2 * p), K ^ (2 * p - 1) := Finset.sum_le_sum fun j hj => by
          rw [Finset.mem_range] at hj; rw [abs_mul, abs_pow, abs_pow]
          calc |a| ^ j * |b| ^ (2 * p - 1 - j) ≤ K ^ j * K ^ (2 * p - 1 - j) :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha j) (pow_le_pow_left₀ (abs_nonneg _) hb _) (by positivity) (by positivity)
            _ = K ^ (j + (2 * p - 1 - j)) := (pow_add K _ _).symm
            _ = K ^ (2 * p - 1) := by congr 1; omega
      _ = ((2 * p : ℕ) : ℝ) * K ^ (2 * p - 1) := by simp
  unfold truncPow
  rw [hcl_eq (c * x), hcl_eq (c * y)]
  calc |min ((cl (c * x)) ^ (2 * p)) (R : ℝ) - min ((cl (c * y)) ^ (2 * p)) (R : ℝ)|
      ≤ |(cl (c * x)) ^ (2 * p) - (cl (c * y)) ^ (2 * p)| := hmin_lip _ _ _
    _ ≤ ((2 * p : ℕ) : ℝ) * K ^ (2 * p - 1) * |cl (c * x) - cl (c * y)| := hpow_lip _ _ (hcl_bd _) (hcl_bd _)
    _ ≤ ((2 * p : ℕ) : ℝ) * K ^ (2 * p - 1) * |c * x - c * y| :=
        mul_le_mul_of_nonneg_left ((hmax_lip _ _ _).trans (hmin_lip _ _ _)) (by positivity)
    _ = |c| * ((2 * p : ℕ) : ℝ) * K ^ (2 * p - 1) * |x - y| := by
        rw [show c * x - c * y = c * (x - y) by ring, abs_mul]; ring

theorem inPosTimeL2Closure_truncPow {m : ℝ} (hm : 0 < m) (c : ℝ) {p : ℕ} (hp : 1 ≤ p) (R : ℕ)
    {X : GFFSample → ℝ} (hX : InPosTimeL2Closure m hm X) :
    InPosTimeL2Closure m hm (fun ω => truncPow c p R (X ω)) :=
  inPosTimeL2Closure_comp_lipschitz_bdd m hm hX (by positivity) (truncPow_lipschitz c hp R) (abs_truncPow_le c p R)

theorem integral_sq_le_os_cauchy_schwarz_bdd {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {F : GFFSample → ℝ} (hF_pos : InPosTimeL2Closure m hm F) {B : ℝ} (hF_bd : ∀ ω, |F ω| ≤ B) :
    (∫ ω, F ω ∂phi4Measure m hm lam hlam) ^ 2 ≤
      ∫ ω, F (gffTimeReflect ω) * F ω ∂phi4Measure m hm lam hlam := by
  let μ := phi4Measure m hm lam hlam
  let Bf := (phi4OSBilinForm m hm lam hlam).toMathlibBilinForm
  let uF : PosTimeObs m hm := ⟨F, hF_pos, ⟨B, hF_bd⟩⟩
  let u1 : PosTimeObs m hm := ⟨fun _ => 1, inPosTimeL2Closure_of_trig m hm (isPosTimeTrig_const m hm 1), ⟨1, fun _ => by norm_num⟩⟩
  have hcs := bilinForm_cauchy_schwarz Bf (phi4OSBilinForm m hm lam hlam).toMathlibBilinForm_isSymm
    (phi4OSBilinForm m hm lam hlam).toMathlibBilinForm_pos u1 uF
  have hB11 : Bf u1 u1 = 1 := by change ∫ _ω, (1 : ℝ) * 1 ∂μ = 1; simp
  have hB1F : Bf u1 uF = ∫ ω, F ω ∂μ := by change ∫ ω, (1 : ℝ) * F ω ∂μ = _; simp
  have hBFF : Bf uF uF = ∫ ω, F (gffTimeReflect ω) * F ω ∂μ := rfl
  rw [hB11, hB1F, hBFF, one_mul] at hcs
  exact hcs

/-- One-step axis-1 reflection doubling for a finite product of truncated even Wick powers
supported on `[0, W] × [0, 1]` (`0 < W ≤ 1/2`). -/
theorem integral_finset_prod_truncPow_double {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (c : ℝ) {p : ℕ} (hp : 1 ≤ p) (R : ℕ)
    {W : ℝ} (hW0 : 0 < W) (hW2 : W ≤ 1 / 2) {M : ℝ} (hM : 0 ≤ M)
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ × ℝ → ℝ)
    (hf_m : ∀ α, Measurable (f α)) (hf_bd : ∀ α, ∀ y ∈ unitSquare, |f α y| ≤ M)
    (hf_supp : ∀ α, ∀ y ∈ unitSquare, W < y.1 → f α y = 0) :
    (∫ ω, ∏ α ∈ S, truncPow c p R (wickLimitRep m hm hn1 (hf_m α) hM (hf_bd α) ω) ∂phi4Measure m hm lam hlam) ^ 2 ≤
      ∫ ω, (∏ α ∈ S, truncPow c p R (wickLimitRep m hm hn1 (hf_m α) hM (hf_bd α) ω)) *
        (∏ α ∈ S, truncPow c p R (wickLimitRep m hm hn1 (measurable_reflectAcrossAxis1 W (hf_m α)) hM
          (abs_reflectAcrossAxis1_le hW2 hM (hf_bd α)) ω)) ∂phi4Measure m hm lam hlam := by
  let μ := phi4Measure m hm lam hlam
  let ref : ι → ℝ × ℝ → ℝ := fun α y => if y.1 ≤ W then f α (W - y.1, y.2) else 0
  have href_m : ∀ α, Measurable (ref α) := fun α =>
    Measurable.ite (measurableSet_Iic.preimage measurable_fst)
      ((hf_m α).comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)) measurable_const
  have href_bd : ∀ α, ∀ y ∈ unitSquare, |ref α y| ≤ M := fun α y hy => by
    dsimp only [ref]; split_ifs with hle
    · exact hf_bd α _ ⟨⟨by linarith, by linarith [hy.1.1]⟩, hy.2⟩
    · simpa using hM
  have href_supp : ∀ α, ∀ y ∈ unitSquare, W < y.1 → ref α y = 0 := fun α y _ hy1 => by
    dsimp only [ref]; exact if_neg (not_le.mpr hy1)
  have htr_m : Measurable timeReflect := (measurable_const.sub measurable_fst).prodMk measurable_snd
  have hz : ∀ t : ℝ, volume {y : ℝ × ℝ | y.1 = t} = 0 := fun t => by
    rw [show {y : ℝ × ℝ | y.1 = t} = {t} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hz2 : volume {y : ℝ × ℝ | y.2 = 1} = 0 := by
    rw [show {y : ℝ × ℝ | y.2 = 1} = (Set.univ : Set ℝ) ×ˢ {(1 : ℝ)} by ext ⟨a, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hcomp_ref : ∀ α, (fun ω => wickLimitRep m hm hn1 (hf_m α) hM (hf_bd α) (gffTranslate (-W, 0) (gffTimeReflect ω))) =ᵐ[gffMeasure m hm]
      wickLimitRep m hm hn1 (href_m α) hM (href_bd α) := fun α => by
    have hfr_m : Measurable (fun y : ℝ × ℝ => fractPt (y.1 - (-W), y.2 - 0)) :=
      measurable_fractPt.comp ((measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const))
    have h1 := wickSmearedLimit_comp_mp hm hn1 (gffTranslateEquiv (-W, 0)) (measurePreserving_gffTranslate m hm (-W, 0))
      (hf_m α) ((hf_m α).comp hfr_m) hM hM (hf_bd α) (fun _ _ => hf_bd α _ (fractPt_mem_unitSquare _))
      (fun N ω => wickSmeared_translate m N n (-W, 0) (hf_m α) hM (hf_bd α) ω)
    have h2 := wickSmearedLimit_comp_mp hm hn1 gffTimeReflectEquiv (measurePreserving_gffTimeReflect m hm)
      ((hf_m α).comp hfr_m) (((hf_m α).comp hfr_m).comp htr_m) hM hM
      (fun _ _ => hf_bd α _ (fractPt_mem_unitSquare _)) (fun _ _ => hf_bd α _ (fractPt_mem_unitSquare _))
      (fun N ω => wickSmeared_timeReflect m N n ((hf_m α).comp hfr_m) hM (fun _ _ => hf_bd α _ (fractPt_mem_unitSquare _)) ω)
    have hae_test : (((f α) ∘ fun y : ℝ × ℝ => fractPt (y.1 - (-W), y.2 - 0)) ∘ timeReflect) =ᵐ[volume.restrict unitSquare] ref α := by
      filter_upwards [ae_restrict_mem measurableSet_unitSquare,
        ae_restrict_of_ae (by rw [ae_iff]; simpa using hz 0 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 0),
        ae_restrict_of_ae (by rw [ae_iff]; simpa using hz W : ∀ᵐ y : ℝ × ℝ, y.1 ≠ W),
        ae_restrict_of_ae (by rw [ae_iff]; simpa using hz 1 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 1),
        ae_restrict_of_ae (by rw [ae_iff]; simpa using hz2 : ∀ᵐ y : ℝ × ℝ, y.2 ≠ 1)] with y hy h0 hWne h1' hy2
      have hy2f : Int.fract y.2 = y.2 := Int.fract_eq_self.mpr ⟨hy.2.1, lt_of_le_of_ne hy.2.2 hy2⟩
      simp only [Function.comp_apply, timeReflect, sub_neg_eq_add, sub_zero, fractPt, hy2f, ref]
      rcases lt_or_gt_of_ne hWne with hlt | hgt
      · have h1_eq : 1 - y.1 + W = (W - y.1) + ((1 : ℤ) : ℝ) := by push_cast; ring
        rw [h1_eq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith [hy.1.1]⟩, if_pos hlt.le]
      · rw [Int.fract_eq_self.mpr ⟨by linarith [hy.1.2], by linarith⟩, if_neg (not_le.mpr hgt)]
        exact hf_supp α _ ⟨⟨by linarith [hy.1.2], by linarith⟩, hy.2⟩ (by linarith [lt_of_le_of_ne hy.1.2 h1'])
    have h3 := wickSmearedLimit_ae_eq_of_ae_test hm hn1 (((hf_m α).comp hfr_m).comp htr_m) (href_m α) hM hM
      (fun _ _ => hf_bd α _ (fractPt_mem_unitSquare _)) (href_bd α) hae_test
    have hrep1 := (measurePreserving_gffTimeReflect m hm).quasiMeasurePreserving.ae
      ((measurePreserving_gffTranslate m hm (-W, 0)).quasiMeasurePreserving.ae (wickLimitRep_ae_eq m hm hn1 (hf_m α) hM (hf_bd α)))
    have h1_tr := (measurePreserving_gffTimeReflect m hm).quasiMeasurePreserving.ae h1
    filter_upwards [hrep1, h1_tr, h2, wickLimitRep_ae_eq m hm hn1 (href_m α) hM (href_bd α)] with ω ha hb hc hd
    change (wickSmearedLimit m hm hn1 (hf_m α) hM (hf_bd α) : GFFSample → ℝ) (gffTranslate (-W, 0) (gffTimeReflect ω)) = _ at hb
    change (wickSmearedLimit m hm hn1 ((hf_m α).comp hfr_m) hM _ : GFFSample → ℝ) (gffTimeReflect ω) = _ at hc
    rw [ha, hb, hc, h3, ← hd]
  let F : GFFSample → ℝ := fun ω => ∏ α ∈ S, truncPow c p R (wickLimitRep m hm hn1 (hf_m α) hM (hf_bd α) ω)
  let G : GFFSample → ℝ := fun ω => F (gffTranslate (-W, 0) (gffTimeReflect ω))
  have hG_pos : InPosTimeL2Closure m hm G := by
    refine inPosTimeL2Closure_finset_prod_bdd m hm S
      (fun α ω => truncPow c p R (wickLimitRep m hm hn1 (hf_m α) hM (hf_bd α) (gffTranslate (-W, 0) (gffTimeReflect ω))))
      (fun _ => (R : ℝ)) (fun α _ => inPosTimeL2Closure_truncPow hm c hp R ?_) (fun _ _ ω => abs_truncPow_le c p R _)
    exact wickSmeared_posTime_inPosTimeL2Closure m hm hn1 hn3 (href_m α) hM (href_bd α)
      (fun y hy hy1 => href_supp α y hy (lt_of_le_of_lt hW2 hy1))
      ((hcomp_ref α).trans (wickLimitRep_ae_eq m hm hn1 (href_m α) hM (href_bd α)))
  have hG_bd : ∀ ω, |G ω| ≤ (R : ℝ) ^ S.card := fun ω => by
    dsimp only [G, F]; rw [Finset.abs_prod]
    calc ∏ α ∈ S, |truncPow c p R _| ≤ ∏ _α ∈ S, (R : ℝ) :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun _ _ => abs_truncPow_le c p R _
      _ = (R : ℝ) ^ S.card := by simp
  have hcs := integral_sq_le_os_cauchy_schwarz_bdd hm hlam hG_pos hG_bd
  have hLHS : ∫ ω, G ω ∂μ = ∫ ω, F ω ∂μ := by
    have htr : ∫ ω, F (gffTranslate (-W, 0) (gffTimeReflectEquiv ω)) ∂μ = ∫ ω, F (gffTranslate (-W, 0) ω) ∂μ :=
      (measurePreserving_gffTimeReflect_phi4 m hm hlam).integral_comp' (f := gffTimeReflectEquiv) (fun ω => F (gffTranslate (-W, 0) ω))
    exact htr.trans (integral_phi4_gffTranslate m hm hlam (-W, 0) F)
  have hRHS_shift : ∫ ω, G (gffTimeReflect ω) * G ω ∂μ =
      ∫ ω, F ω * F (gffTranslate (-W, 0) (gffTimeReflect (gffTranslate (W, 0) ω))) ∂μ := by
    rw [← integral_phi4_gffTranslate m hm hlam (W, 0) (fun ω => G (gffTimeReflect ω) * G ω)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only [G]; rw [gffTimeReflect_involutive, gffTranslate_add, neg_add_cancel, add_zero, gffTranslate_zero]
  have hcomp_ax : ∀ α, (fun ω => wickLimitRep m hm hn1 (hf_m α) hM (hf_bd α) (gffTranslate (-W, 0) (gffTimeReflect (gffTranslate (W, 0) ω)))) =ᵐ[gffMeasure m hm]
      wickLimitRep m hm hn1 (measurable_reflectAcrossAxis1 W (hf_m α)) hM (abs_reflectAcrossAxis1_le hW2 hM (hf_bd α)) := fun α => by
    have hfr_m : Measurable (fun y : ℝ × ℝ => fractPt (y.1 - W, y.2 - 0)) :=
      measurable_fractPt.comp ((measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const))
    have hsh := wickSmearedLimit_comp_mp hm hn1 (gffTranslateEquiv (W, 0)) (measurePreserving_gffTranslate m hm (W, 0))
      (href_m α) ((href_m α).comp hfr_m) hM hM (href_bd α) (fun _ _ => href_bd α _ (fractPt_mem_unitSquare _))
      (fun N ω => wickSmeared_translate m N n (W, 0) (href_m α) hM (href_bd α) ω)
    have hae_t : ((ref α) ∘ fun y : ℝ × ℝ => fractPt (y.1 - W, y.2 - 0)) =ᵐ[volume.restrict unitSquare] reflectAcrossAxis1 W (f α) := by
      filter_upwards [ae_restrict_mem measurableSet_unitSquare,
        ae_restrict_of_ae (by rw [ae_iff]; simpa using hz 0 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 0),
        ae_restrict_of_ae (by rw [ae_iff]; simpa using hz W : ∀ᵐ y : ℝ × ℝ, y.1 ≠ W),
        ae_restrict_of_ae (by rw [ae_iff]; simpa using hz 1 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 1),
        ae_restrict_of_ae (by rw [ae_iff]; simpa using hz2 : ∀ᵐ y : ℝ × ℝ, y.2 ≠ 1)] with y hy h0 hWne h1' hy2
      have hy2f : Int.fract y.2 = y.2 := Int.fract_eq_self.mpr ⟨hy.2.1, lt_of_le_of_ne hy.2.2 hy2⟩
      simp only [Function.comp_apply, sub_zero, fractPt, hy2f, ref, reflectAcrossAxis1]
      rcases lt_or_gt_of_ne hWne with hlt | hgt
      · have h1_eq : y.1 - W = (y.1 - W + 1) + ((-1 : ℤ) : ℝ) := by push_cast; ring
        rw [h1_eq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith [hy.1.1], by linarith⟩,
          if_neg (by linarith [lt_of_le_of_ne hy.1.1 (Ne.symm h0)]), if_neg (fun h => by linarith [h.1])]
      · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith [hy.1.2]⟩]
        by_cases h2w : y.1 ≤ 2 * W
        · rw [if_pos (by linarith), if_pos ⟨hgt.le, h2w⟩]; congr 1; exact Prod.ext (by ring) rfl
        · rw [if_neg (by linarith), if_neg (fun h => h2w h.2)]
    have hEq := wickSmearedLimit_ae_eq_of_ae_test hm hn1 ((href_m α).comp hfr_m)
      (measurable_reflectAcrossAxis1 W (hf_m α)) hM hM
      (fun _ _ => href_bd α _ (fractPt_mem_unitSquare _)) (abs_reflectAcrossAxis1_le hW2 hM (hf_bd α)) hae_t
    have hstep1 := (measurePreserving_gffTranslate m hm (W, 0)).quasiMeasurePreserving.ae (hcomp_ref α)
    have hrep_ref := (measurePreserving_gffTranslate m hm (W, 0)).quasiMeasurePreserving.ae (wickLimitRep_ae_eq m hm hn1 (href_m α) hM (href_bd α))
    filter_upwards [hstep1, hrep_ref, hsh, wickLimitRep_ae_eq m hm hn1 (measurable_reflectAcrossAxis1 W (hf_m α)) hM (abs_reflectAcrossAxis1_le hW2 hM (hf_bd α))] with ω ha hb hc hd
    change (wickSmearedLimit m hm hn1 (href_m α) hM (href_bd α) : GFFSample → ℝ) (gffTranslate (W, 0) ω) = _ at hc
    rw [ha, hb, hc, hEq, ← hd]
  have hRHS_eq : ∫ ω, F ω * F (gffTranslate (-W, 0) (gffTimeReflect (gffTranslate (W, 0) ω))) ∂μ =
      ∫ ω, F ω * ∏ α ∈ S, truncPow c p R (wickLimitRep m hm hn1 (measurable_reflectAcrossAxis1 W (hf_m α)) hM
        (abs_reflectAcrossAxis1_le hW2 hM (hf_bd α)) ω) ∂μ := by
    refine integral_congr_ae (ae_phi4_of_ae_gff hm hlam ?_)
    filter_upwards [ae_all_iff.mpr (fun α : {x // x ∈ S} => hcomp_ax α.1)] with ω hω
    congr 1; exact Finset.prod_congr rfl fun α hα => by rw [hω ⟨α, hα⟩]
  rw [hLHS, hRHS_shift, hRHS_eq] at hcs
  exact hcs

end

end SymmetryPhysics.QFT2D.Phi42D
