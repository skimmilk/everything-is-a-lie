/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DChessTile

/-!
# 2D Fröhlich–Simon Product Chessboard Inequality and Free-GFF Moment Reduction

Proves the 2D Product Chessboard Inequality on periodic tori `T²_{2^k}` for even powers
`(c * W_n(h))^{2p}` of smeared Wick powers (`n ∈ {1, 2, 3}`, `p ≥ 1`) and reduces their
interacting moments to pure free-GFF product expectations:

1. **Axis-1 Reflection Doubling (`integral_finset_prod_truncPow_double`,
   `integral_finset_prod_tileAxis1_pow`):** applies OS Cauchy–Schwarz to finite products of
   truncated even Wick powers supported on `[0, W] × [0, 1]` and iterates `k` doublings along
   axis 1.
2. **Product Chessboard Inequality (`chessboard_prod_wick_pow_unitCell`):** iterates `k`
   horizontal doublings, swaps coordinates, iterates `k` vertical doublings, swaps back, and
   passes the truncation `R → ∞` by monotone convergence.
3. **Master Cauchy–Schwarz Reduction (`chessboard_wick_moment_le_gff`,
   `chessboard_wick_moment_integrable_and_le`):** combines `1 ≤ Z_{T²_L}` and the quartic
   Nelson bound via `ℝ≥0∞` Cauchy–Schwarz to reduce interacting even Wick moments to pure
   free-GFF product expectations and deduce `k`-independent `L¹` integrability and moment bounds.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Iterated Axis-1 Reflection Doubling on Finite Families of Tiles -/

private lemma integral_finset_prod_tileAxis1_pow {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (c : ℝ) {p : ℕ} (hp : 1 ≤ p) (R k : ℕ)
    {M : ℝ} (hM : 0 ≤ M) {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ × ℝ → ℝ)
    (hf_m : ∀ α, Measurable (f α)) (hf_bd : ∀ α, ∀ y ∈ unitSquare, |f α y| ≤ M)
    (hf_supp : ∀ α, ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.1 → f α y = 0) :
    ∀ s : ℕ, s ≤ k →
      (∫ ω, ∏ α : ι, truncPow c p R (wickLimitRep m hm hn1 (hf_m α) hM (hf_bd α) ω) ∂phi4Measure m hm lam hlam) ^ (2 ^ s) ≤
        ∫ ω, ∏ i : Fin (2 ^ s), ∏ α : ι, truncPow c p R
          (wickLimitRep m hm hn1 (measurable_tileAxis1 k (hf_m α) i.1) hM (abs_tileAxis1_le k hM (hf_bd α) i.1) ω)
          ∂phi4Measure m hm lam hlam := by
  intro s
  induction s with
  | zero =>
    intro _; rw [pow_zero, pow_one]
    refine le_of_eq (integral_congr_ae (ae_phi4_of_ae_gff hm hlam ?_))
    have hae_0 : ∀ α, wickLimitRep m hm hn1 (hf_m α) hM (hf_bd α) =ᵐ[gffMeasure m hm]
        wickLimitRep m hm hn1 (measurable_tileAxis1 k (hf_m α) 0) hM (abs_tileAxis1_le k hM (hf_bd α) 0) := fun α => by
      have hEq := wickSmearedLimit_ae_eq_of_ae_test hm hn1 (hf_m α) (measurable_tileAxis1 k (hf_m α) 0) hM hM
        (hf_bd α) (abs_tileAxis1_le k hM (hf_bd α) 0) ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
          unfold tileAxis1 chessCoord; simp only [Nat.cast_zero, zero_mul, zero_add, one_mul, Nat.zero_mod, ↓reduceIte, sub_zero]
          split_ifs with hc
          · rfl
          · exact hf_supp α y hy (by by_contra hle; push Not at hle; exact hc ⟨hy.1.1, hle⟩))
      filter_upwards [wickLimitRep_ae_eq m hm hn1 (hf_m α) hM (hf_bd α),
        wickLimitRep_ae_eq m hm hn1 (measurable_tileAxis1 k (hf_m α) 0) hM (abs_tileAxis1_le k hM (hf_bd α) 0)] with ω ha hb
      rw [ha, hEq, ← hb]
    filter_upwards [ae_all_iff.mpr hae_0] with ω hω
    rw [Fin.prod_univ_one]; exact Finset.prod_congr rfl fun α _ => by rw [hω α]
  | succ s ih =>
    intro hsk
    let W : ℝ := ((2 ^ s : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ)⁻¹
    have hW0 : 0 < W := by dsimp [W]; positivity
    have hW2 : W ≤ 1 / 2 := by
      dsimp [W]; rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow : 2 * 2 ^ s ≤ 2 ^ k := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hsk
      have : (2 : ℝ) * ((2 ^ s : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hpow
      linarith
    have hsupp_s : ∀ q : Fin (2 ^ s) × ι, ∀ y ∈ unitSquare, W < y.1 → tileAxis1 k (f q.2) q.1.1 y = 0 := fun ⟨i, α⟩ y _ hyW => by
      unfold tileAxis1; dsimp only; rw [if_neg]; intro hc
      have hle : ((i.1 : ℝ) + 1) * ((2 ^ k : ℕ) : ℝ)⁻¹ ≤ W := by
        dsimp [W]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (show i.1 + 1 ≤ 2 ^ s from i.2)
      linarith
    have hstep := integral_finset_prod_truncPow_double hm hlam hn1 hn3 c hp R hW0 hW2 hM
      (Finset.univ : Finset (Fin (2 ^ s) × ι)) (fun q => tileAxis1 k (f q.2) q.1.1)
      (fun q => measurable_tileAxis1 k (hf_m q.2) q.1.1)
      (fun q => abs_tileAxis1_le k hM (hf_bd q.2) q.1.1) hsupp_s
    have hprod_lhs : ∀ ω, (∏ q : Fin (2 ^ s) × ι, truncPow c p R
        (wickLimitRep m hm hn1 (measurable_tileAxis1 k (hf_m q.2) q.1.1) hM (abs_tileAxis1_le k hM (hf_bd q.2) q.1.1) ω)) =
        ∏ i : Fin (2 ^ s), ∏ α : ι, truncPow c p R
          (wickLimitRep m hm hn1 (measurable_tileAxis1 k (hf_m α) i.1) hM (abs_tileAxis1_le k hM (hf_bd α) i.1) ω) := fun ω =>
      Fintype.prod_prod_type _
    have hprod_rhs : (fun ω => (∏ q : Fin (2 ^ s) × ι, truncPow c p R
          (wickLimitRep m hm hn1 (measurable_tileAxis1 k (hf_m q.2) q.1.1) hM (abs_tileAxis1_le k hM (hf_bd q.2) q.1.1) ω)) *
        (∏ q : Fin (2 ^ s) × ι, truncPow c p R
          (wickLimitRep m hm hn1 (measurable_reflectAcrossAxis1 W (measurable_tileAxis1 k (hf_m q.2) q.1.1)) hM
            (abs_reflectAcrossAxis1_le hW2 hM (abs_tileAxis1_le k hM (hf_bd q.2) q.1.1)) ω))) =ᵐ[phi4Measure m hm lam hlam]
        fun ω => ∏ i : Fin (2 ^ (s + 1)), ∏ α : ι, truncPow c p R
          (wickLimitRep m hm hn1 (measurable_tileAxis1 k (hf_m α) i.1) hM (abs_tileAxis1_le k hM (hf_bd α) i.1) ω) := by
      refine ae_phi4_of_ae_gff hm hlam ?_
      have hae_q : ∀ q : Fin (2 ^ s) × ι,
          wickLimitRep m hm hn1 (measurable_reflectAcrossAxis1 W (measurable_tileAxis1 k (hf_m q.2) q.1.1)) hM
            (abs_reflectAcrossAxis1_le hW2 hM (abs_tileAxis1_le k hM (hf_bd q.2) q.1.1)) =ᵐ[gffMeasure m hm]
          wickLimitRep m hm hn1 (measurable_tileAxis1 k (hf_m q.2) (2 ^ (s + 1) - 1 - q.1.1)) hM
            (abs_tileAxis1_le k hM (hf_bd q.2) (2 ^ (s + 1) - 1 - q.1.1)) := fun q => by
        have hEq := wickSmearedLimit_ae_eq_of_ae_test hm hn1
          (measurable_reflectAcrossAxis1 W (measurable_tileAxis1 k (hf_m q.2) q.1.1))
          (measurable_tileAxis1 k (hf_m q.2) (2 ^ (s + 1) - 1 - q.1.1)) hM hM
          (abs_reflectAcrossAxis1_le hW2 hM (abs_tileAxis1_le k hM (hf_bd q.2) q.1.1))
          (abs_tileAxis1_le k hM (hf_bd q.2) (2 ^ (s + 1) - 1 - q.1.1))
          (Eventually.of_forall fun y => reflectAcrossAxis1_tileAxis1 k s (f q.2) q.1.2 y)
        filter_upwards [wickLimitRep_ae_eq m hm hn1 (measurable_reflectAcrossAxis1 W (measurable_tileAxis1 k (hf_m q.2) q.1.1)) hM
            (abs_reflectAcrossAxis1_le hW2 hM (abs_tileAxis1_le k hM (hf_bd q.2) q.1.1)),
          wickLimitRep_ae_eq m hm hn1 (measurable_tileAxis1 k (hf_m q.2) (2 ^ (s + 1) - 1 - q.1.1)) hM
            (abs_tileAxis1_le k hM (hf_bd q.2) (2 ^ (s + 1) - 1 - q.1.1))] with ω ha hb
        rw [ha, hEq, ← hb]
      filter_upwards [ae_all_iff.mpr hae_q] with ω hω
      simp_rw [Fintype.prod_prod_type]
      let P : ℕ → ℝ := fun idx => ∏ α : ι, truncPow c p R
        (wickLimitRep m hm hn1 (measurable_tileAxis1 k (hf_m α) idx) hM (abs_tileAxis1_le k hM (hf_bd α) idx) ω)
      have h2eq : (∏ i : Fin (2 ^ s), ∏ α : ι, truncPow c p R
          (wickLimitRep m hm hn1 (measurable_reflectAcrossAxis1 W (measurable_tileAxis1 k (hf_m α) i.1)) hM
            (abs_reflectAcrossAxis1_le hW2 hM (abs_tileAxis1_le k hM (hf_bd α) i.1)) ω)) =
          ∏ i : Fin (2 ^ s), P (2 ^ (s + 1) - 1 - i.1) :=
        Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun α _ => by rw [hω (i, α)]
      rw [h2eq]
      change (∏ i : Fin (2 ^ s), P i.1) * (∏ i : Fin (2 ^ s), P (2 ^ (s + 1) - 1 - i.1)) =
        ∏ i : Fin (2 ^ (s + 1)), P i.1
      rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin (2 ^ (s + 1))))) (p := fun i => i.1 < 2 ^ s)]
      congr 1
      · refine Finset.prod_nbij (fun i : Fin (2 ^ s) => (⟨i.1, lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by norm_num) (by omega))⟩ : Fin (2 ^ (s + 1))))
          (fun i _ => by simp [i.2]) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j hj => by simp at hj; exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      · have h2p : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
        refine Finset.prod_nbij (fun i : Fin (2 ^ s) => (⟨2 ^ (s + 1) - 1 - i.1, by omega⟩ : Fin (2 ^ (s + 1))))
          (fun i _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega)
          (fun a _ b _ h => Fin.ext (by have hab := Fin.mk.inj h; have := a.2; have := b.2; omega))
          (fun j hj => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
            have hj2 : j.1 < 2 ^ (s + 1) := j.2
            refine ⟨⟨2 ^ (s + 1) - 1 - j.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
          (fun _ _ => rfl)
    have hnn : 0 ≤ ∫ ω, ∏ α : ι, truncPow c p R (wickLimitRep m hm hn1 (hf_m α) hM (hf_bd α) ω) ∂phi4Measure m hm lam hlam :=
      integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => truncPow_nonneg _ _ _ _
    rw [pow_succ, pow_mul]
    calc _ ≤ (∫ ω, ∏ i : Fin (2 ^ s), ∏ α : ι, truncPow c p R
            (wickLimitRep m hm hn1 (measurable_tileAxis1 k (hf_m α) i.1) hM (abs_tileAxis1_le k hM (hf_bd α) i.1) ω)
            ∂phi4Measure m hm lam hlam) ^ 2 := pow_le_pow_left₀ (pow_nonneg hnn _) (ih (by omega)) 2
      _ = (∫ ω, ∏ q : Fin (2 ^ s) × ι, truncPow c p R
            (wickLimitRep m hm hn1 (measurable_tileAxis1 k (hf_m q.2) q.1.1) hM (abs_tileAxis1_le k hM (hf_bd q.2) q.1.1) ω)
            ∂phi4Measure m hm lam hlam) ^ 2 := by congr 1; exact integral_congr_ae (Eventually.of_forall fun ω => (hprod_lhs ω).symm)
      _ ≤ _ := hstep
      _ = _ := integral_congr_ae hprod_rhs

private lemma ennreal_iSup_pow_nat {a : ℕ → ℝ≥0∞} (hmono : Monotone a) (N : ℕ) :
    (⨆ R : ℕ, a R) ^ N = ⨆ R : ℕ, (a R) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, ih]
    refine le_antisymm ?_ (iSup_le fun R => by
      rw [pow_succ]; exact mul_le_mul' (le_iSup (fun r => a r ^ N) R) (le_iSup a R))
    rw [ENNReal.iSup_mul]
    refine iSup_le fun R₁ => ?_; rw [ENNReal.mul_iSup]
    refine iSup_le fun R₂ => le_iSup_of_le (max R₁ R₂) ?_
    rw [pow_succ]
    exact mul_le_mul' (pow_le_pow_left' (hmono (le_max_left R₁ R₂)) N) (hmono (le_max_right R₁ R₂))

/-! ### 2. 2D Fröhlich–Simon Product Chessboard Inequality -/

/-- **2D Fröhlich–Simon Product Chessboard Inequality for Even Wick Powers:**
for every `k : ℕ`, `m > 0`, `lam > 0`, `n ∈ {1, 2, 3}`, `p ≥ 1`, `c : ℝ`, bounded measurable `h`
supported on `[0, 2^{-k}]²`, and any measurable representatives `W i j` of
`wickSmearedLimit (torusMass (2^k) m) hLm hn1` for `chessTile k h i j`,
`(∫⁻ (c * W_{0,0})^{2p} ∂μ_k)^{(2^k)^2} ≤ ∫⁻ ∏_{i,j} (c * W_{i,j})^{2p} ∂μ_k`. -/
theorem chessboard_prod_wick_pow_unitCell (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) {p : ℕ} (hp : 1 ≤ p) (c : ℝ)
    {h : ℝ × ℝ → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M)
    (hh_s1 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.1 → h y = 0)
    (hh_s2 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.2 → h y = 0)
    (W : Fin (2 ^ k) → Fin (2 ^ k) → GFFSample → ℝ)
    (hW_ae : ∀ i j, W i j =ᵐ[torusGFFMeasure (2 ^ k) Nat.one_le_two_pow m hm]
      (wickSmearedLimit (torusMass (2 ^ k) m) (by unfold torusMass; positivity) hn1
        (measurable_chessTile k hh_meas i j) hM (fun y _ => abs_chessTile_le k hM hh_bd i j y) : GFFSample → ℝ)) :
    let hL : 0 < 2 ^ k := by positivity
    (∫⁻ ω, ENNReal.ofReal ((c * W ⟨0, hL⟩ ⟨0, hL⟩ ω) ^ (2 * p)) ∂torusMeasure (2 ^ k) hL m hm lam hlam.le) ^ ((2 ^ k) ^ 2) ≤
      ∫⁻ ω, ∏ i : Fin (2 ^ k), ∏ j : Fin (2 ^ k),
        ENNReal.ofReal ((c * W i j ω) ^ (2 * p)) ∂torusMeasure (2 ^ k) hL m hm lam hlam.le := by
  intro hL
  have hLm : 0 < torusMass (2 ^ k) m := by unfold torusMass; positivity
  have hlamL : 0 ≤ torusCoupling (2 ^ k) lam := by unfold torusCoupling; positivity
  let μ := torusMeasure (2 ^ k) hL m hm lam hlam.le
  let mL := torusMass (2 ^ k) m
  let WR : Fin (2 ^ k) → Fin (2 ^ k) → GFFSample → ℝ := fun i j =>
    wickLimitRep mL hLm hn1 (measurable_chessTile k hh_meas i j) hM (fun y _ => abs_chessTile_le k hM hh_bd i j y)
  have hstepR : ∀ R : ℕ,
      (∫⁻ ω, ENNReal.ofReal (truncPow c p R (WR ⟨0, hL⟩ ⟨0, hL⟩ ω)) ∂μ) ^ ((2 ^ k) ^ 2) ≤
        ∫⁻ ω, ∏ i : Fin (2 ^ k), ∏ j : Fin (2 ^ k), ENNReal.ofReal ((c * WR i j ω) ^ (2 * p)) ∂μ := fun R => by
    have h1 := integral_finset_prod_tileAxis1_pow hLm hlamL hn1 hn3 c hp R k hM (ι := Unit)
      (fun _ => h) (fun _ => hh_meas) (fun _ => hh_bd) (fun _ => hh_s1) k le_rfl
    have h1_lhs : ∫ ω, truncPow c p R (WR ⟨0, hL⟩ ⟨0, hL⟩ ω) ∂μ =
        ∫ ω, ∏ _α : Unit, truncPow c p R (wickLimitRep mL hLm hn1 hh_meas hM hh_bd ω) ∂μ := by
      simp only [Finset.univ_unique, Finset.prod_singleton]
      refine integral_congr_ae (ae_torus_of_ae_gff hL hm hlam.le ?_)
      have hEq := wickSmearedLimit_chessTile_zero_zero k hLm hn1 hh_meas hM hh_bd hh_s1 hh_s2
      filter_upwards [wickLimitRep_ae_eq mL hLm hn1 (measurable_chessTile k hh_meas ⟨0, hL⟩ ⟨0, hL⟩) hM
          (fun y _ => abs_chessTile_le k hM hh_bd ⟨0, hL⟩ ⟨0, hL⟩ y),
        wickLimitRep_ae_eq mL hLm hn1 hh_meas hM hh_bd] with ω ha hb
      dsimp only [WR]; rw [ha, hEq, ← hb]
    have h1_rhs : ∫ ω, ∏ i : Fin (2 ^ k), ∏ _α : Unit, truncPow c p R
          (wickLimitRep mL hLm hn1 (measurable_tileAxis1 k hh_meas i.1) hM (abs_tileAxis1_le k hM hh_bd i.1) ω) ∂μ =
        ∫ ω, ∏ i : Fin (2 ^ k), truncPow c p R (WR i ⟨0, hL⟩ ω) ∂μ := by
      simp only [Finset.univ_unique, Finset.prod_singleton]
      refine integral_congr_ae (ae_torus_of_ae_gff hL hm hlam.le ?_)
      have hae_i : ∀ i : Fin (2 ^ k),
          wickLimitRep mL hLm hn1 (measurable_tileAxis1 k hh_meas i.1) hM (abs_tileAxis1_le k hM hh_bd i.1) =ᵐ[gffMeasure mL hLm]
          WR i ⟨0, hL⟩ := fun i => by
        have hEq := wickSmearedLimit_ae_eq_of_ae_test hLm hn1
          (measurable_tileAxis1 k hh_meas i.1) (measurable_chessTile k hh_meas i ⟨0, hL⟩) hM hM
          (abs_tileAxis1_le k hM hh_bd i.1) (fun y _ => abs_chessTile_le k hM hh_bd i ⟨0, hL⟩ y)
          ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
            unfold tileAxis1 chessTile; dsimp only
            simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]
            by_cases ha : (i.1 : ℝ) * ((2 ^ k : ℕ) : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((i.1 : ℝ) + 1) * ((2 ^ k : ℕ) : ℝ)⁻¹
            · rw [if_pos ha]
              by_cases hb : y.2 ≤ ((2 ^ k : ℕ) : ℝ)⁻¹
              · rw [if_pos ⟨ha.1, ha.2, hy.2.1, hb⟩]; congr 1; exact Prod.ext rfl (by unfold chessCoord; simp)
              · rw [if_neg fun h => hb h.2.2.2]
                have hw1 : ((2 ^ k : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow)
                have hc1 := chessCoord_mem_Icc ((2 ^ k : ℕ) : ℝ)⁻¹ i.1 ha.1 ha.2
                exact hh_s2 _ ⟨⟨hc1.1, hc1.2.trans hw1⟩, hy.2⟩ (lt_of_not_ge hb)
            · rw [if_neg ha, if_neg fun h => ha ⟨h.1, h.2.1⟩])
        filter_upwards [wickLimitRep_ae_eq mL hLm hn1 (measurable_tileAxis1 k hh_meas i.1) hM (abs_tileAxis1_le k hM hh_bd i.1),
          wickLimitRep_ae_eq mL hLm hn1 (measurable_chessTile k hh_meas i ⟨0, hL⟩) hM (fun y _ => abs_chessTile_le k hM hh_bd i ⟨0, hL⟩ y)] with ω ha hb
        dsimp only [WR]; rw [ha, hEq, ← hb]
      filter_upwards [ae_all_iff.mpr hae_i] with ω hω
      exact Finset.prod_congr rfl fun i _ => by rw [hω i]
    let hs : ℝ × ℝ → ℝ := fun z => h (z.2, z.1)
    have hhs_m : Measurable hs := hh_meas.comp measurable_swap
    have hhs_bd : ∀ y ∈ unitSquare, |hs y| ≤ M := fun _ hy => hh_bd _ ⟨hy.2, hy.1⟩
    let WRs : Fin (2 ^ k) → Fin (2 ^ k) → GFFSample → ℝ := fun j i =>
      wickLimitRep mL hLm hn1 (measurable_chessTile k hhs_m j i) hM (fun y _ => abs_chessTile_le k hM hhs_bd j i y)
    have hswap_ae : ∀ i j : Fin (2 ^ k), (fun ω => WR i j (gffSwap ω)) =ᵐ[gffMeasure mL hLm] WRs j i := fun i j => by
      have hsw := wickSmearedLimit_comp_mp hLm hn1 gffSwapEquiv (measurePreserving_gffSwap mL hLm)
        (measurable_chessTile k hh_meas i j) ((measurable_chessTile k hh_meas i j).comp measurable_swap) hM hM
        (fun y _ => abs_chessTile_le k hM hh_bd i j y) (fun y _ => abs_chessTile_le k hM hh_bd i j (y.2, y.1))
        (fun N ω => wickSmeared_swap mL N n ω)
      have hEq := wickSmearedLimit_ae_eq_of_ae_test hLm hn1
        ((measurable_chessTile k hh_meas i j).comp measurable_swap) (measurable_chessTile k hhs_m j i) hM hM
        (fun y _ => abs_chessTile_le k hM hh_bd i j (y.2, y.1)) (fun y _ => abs_chessTile_le k hM hhs_bd j i y)
        (Eventually.of_forall fun y => chessTile_swap k h i j y)
      have h1_sw := (measurePreserving_gffSwap mL hLm).quasiMeasurePreserving.ae
        (wickLimitRep_ae_eq mL hLm hn1 (measurable_chessTile k hh_meas i j) hM (fun y _ => abs_chessTile_le k hM hh_bd i j y))
      filter_upwards [h1_sw, hsw, wickLimitRep_ae_eq mL hLm hn1 (measurable_chessTile k hhs_m j i) hM (fun y _ => abs_chessTile_le k hM hhs_bd j i y)] with ω ha hb hc
      dsimp only [WR, WRs]
      change (wickSmearedLimit mL hLm hn1 (measurable_chessTile k hh_meas i j) hM _ : GFFSample → ℝ) (gffSwap ω) = _ at hb
      rw [ha, hb, hEq, ← hc]
    have hswap1 : ∫ ω, ∏ i : Fin (2 ^ k), truncPow c p R (WR i ⟨0, hL⟩ ω) ∂μ =
        ∫ ω, ∏ i : Fin (2 ^ k), truncPow c p R (WRs ⟨0, hL⟩ i ω) ∂μ := by
      dsimp only [μ, torusMeasure]
      rw [← integral_phi4_gffSwap mL hLm hlamL (fun ω => ∏ i : Fin (2 ^ k), truncPow c p R (WR i ⟨0, hL⟩ ω))]
      refine integral_congr_ae (ae_phi4_of_ae_gff hLm hlamL ?_)
      filter_upwards [ae_all_iff.mpr fun i => hswap_ae i ⟨0, hL⟩] with ω hω
      exact Finset.prod_congr rfl fun i _ => by rw [hω i]
    have h2 := integral_finset_prod_tileAxis1_pow hLm hlamL hn1 hn3 c hp R k hM (ι := Fin (2 ^ k))
      (fun i => chessTile k hs ⟨0, hL⟩ i)
      (fun i => measurable_chessTile k hhs_m ⟨0, hL⟩ i)
      (fun i y _ => abs_chessTile_le k hM hhs_bd ⟨0, hL⟩ i y)
      (fun i y _ hy1 => by unfold chessTile; dsimp only; simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]; exact if_neg fun hc => by linarith [hc.2.1])
      k le_rfl
    have h2_rhs : ∫ ω, ∏ j : Fin (2 ^ k), ∏ i : Fin (2 ^ k), truncPow c p R
          (wickLimitRep mL hLm hn1 (measurable_tileAxis1 k (measurable_chessTile k hhs_m ⟨0, hL⟩ i) j.1) hM
            (abs_tileAxis1_le k hM (fun y _ => abs_chessTile_le k hM hhs_bd ⟨0, hL⟩ i y) j.1) ω) ∂μ =
        ∫ ω, ∏ i : Fin (2 ^ k), ∏ j : Fin (2 ^ k), truncPow c p R (WR i j ω) ∂μ := by
      have htile_eq : ∀ j i : Fin (2 ^ k), ∀ y : ℝ × ℝ,
          tileAxis1 k (chessTile k hs ⟨0, hL⟩ i) j.1 y = chessTile k hs j i y := fun j i y => by
        unfold tileAxis1 chessTile; dsimp only; simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]
        by_cases h1' : (j.1 : ℝ) * ((2 ^ k : ℕ) : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((j.1 : ℝ) + 1) * ((2 ^ k : ℕ) : ℝ)⁻¹
        · have hc := chessCoord_mem_Icc ((2 ^ k : ℕ) : ℝ)⁻¹ j.1 h1'.1 h1'.2
          rw [if_pos h1']
          by_cases h2' : (i.1 : ℝ) * ((2 ^ k : ℕ) : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((i.1 : ℝ) + 1) * ((2 ^ k : ℕ) : ℝ)⁻¹
          · rw [if_pos ⟨hc.1, hc.2, h2'.1, h2'.2⟩, if_pos ⟨h1'.1, h1'.2, h2'.1, h2'.2⟩]
            congr 1; exact Prod.ext (by unfold chessCoord; simp) rfl
          · rw [if_neg fun h => h2' ⟨h.2.2.1, h.2.2.2⟩, if_neg fun h => h2' ⟨h.2.2.1, h.2.2.2⟩]
        · rw [if_neg h1', if_neg fun h => h1' ⟨h.1, h.2.1⟩]
      have hstep_s : ∫ ω, ∏ j : Fin (2 ^ k), ∏ i : Fin (2 ^ k), truncPow c p R
            (wickLimitRep mL hLm hn1 (measurable_tileAxis1 k (measurable_chessTile k hhs_m ⟨0, hL⟩ i) j.1) hM
              (abs_tileAxis1_le k hM (fun y _ => abs_chessTile_le k hM hhs_bd ⟨0, hL⟩ i y) j.1) ω) ∂μ =
          ∫ ω, ∏ j : Fin (2 ^ k), ∏ i : Fin (2 ^ k), truncPow c p R (WRs j i ω) ∂μ := by
        refine integral_congr_ae (ae_torus_of_ae_gff hL hm hlam.le ?_)
        have hae_ji : ∀ q : Fin (2 ^ k) × Fin (2 ^ k),
            wickLimitRep mL hLm hn1 (measurable_tileAxis1 k (measurable_chessTile k hhs_m ⟨0, hL⟩ q.2) q.1.1) hM
              (abs_tileAxis1_le k hM (fun y _ => abs_chessTile_le k hM hhs_bd ⟨0, hL⟩ q.2 y) q.1.1) =ᵐ[gffMeasure mL hLm]
            WRs q.1 q.2 := fun ⟨j, i⟩ => by
          have hEq := wickSmearedLimit_ae_eq_of_ae_test hLm hn1
            (measurable_tileAxis1 k (measurable_chessTile k hhs_m ⟨0, hL⟩ i) j.1) (measurable_chessTile k hhs_m j i) hM hM
            (abs_tileAxis1_le k hM (fun y _ => abs_chessTile_le k hM hhs_bd ⟨0, hL⟩ i y) j.1)
            (fun y _ => abs_chessTile_le k hM hhs_bd j i y) (Eventually.of_forall fun y => htile_eq j i y)
          filter_upwards [wickLimitRep_ae_eq mL hLm hn1 (measurable_tileAxis1 k (measurable_chessTile k hhs_m ⟨0, hL⟩ i) j.1) hM
              (abs_tileAxis1_le k hM (fun y _ => abs_chessTile_le k hM hhs_bd ⟨0, hL⟩ i y) j.1),
            wickLimitRep_ae_eq mL hLm hn1 (measurable_chessTile k hhs_m j i) hM (fun y _ => abs_chessTile_le k hM hhs_bd j i y)] with ω ha hb
          dsimp only [WRs]; rw [ha, hEq, ← hb]
        filter_upwards [ae_all_iff.mpr hae_ji] with ω hω
        exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => by rw [hω (j, i)]
      rw [hstep_s]; dsimp only [μ, torusMeasure]
      rw [← integral_phi4_gffSwap mL hLm hlamL (fun ω => ∏ i : Fin (2 ^ k), ∏ j : Fin (2 ^ k), truncPow c p R (WR i j ω))]
      refine integral_congr_ae (ae_phi4_of_ae_gff hLm hlamL ?_)
      filter_upwards [ae_all_iff.mpr fun q : Fin (2 ^ k) × Fin (2 ^ k) => hswap_ae q.1 q.2] with ω hω
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by rw [hω (i, j)]
    have hreal : (∫ ω, truncPow c p R (WR ⟨0, hL⟩ ⟨0, hL⟩ ω) ∂μ) ^ ((2 ^ k) ^ 2) ≤
        ∫ ω, ∏ i : Fin (2 ^ k), ∏ j : Fin (2 ^ k), truncPow c p R (WR i j ω) ∂μ := by
      have h1' : (∫ ω, truncPow c p R (WR ⟨0, hL⟩ ⟨0, hL⟩ ω) ∂μ) ^ (2 ^ k) ≤
          ∫ ω, ∏ i : Fin (2 ^ k), truncPow c p R (WRs ⟨0, hL⟩ i ω) ∂μ := by
        rw [h1_lhs, ← hswap1, ← h1_rhs]; exact h1
      have hnn : 0 ≤ ∫ ω, truncPow c p R (WR ⟨0, hL⟩ ⟨0, hL⟩ ω) ∂μ :=
        integral_nonneg fun _ => truncPow_nonneg _ _ _ _
      rw [sq, pow_mul]
      exact (pow_le_pow_left₀ (pow_nonneg hnn _) h1' (2 ^ k)).trans (by rw [← h2_rhs]; exact h2)
    have hint_L : Integrable (fun ω => truncPow c p R (WR ⟨0, hL⟩ ⟨0, hL⟩ ω)) μ :=
      (integrable_const (R : ℝ)).mono'
        ((((continuous_const.mul continuous_id).pow (2 * p)).min continuous_const).measurable.comp
          (measurable_wickLimitRep mL hLm hn1 _ hM _)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using abs_truncPow_le c p R _)
    have hint_R : Integrable (fun ω => ∏ i : Fin (2 ^ k), ∏ j : Fin (2 ^ k), truncPow c p R (WR i j ω)) μ :=
      (integrable_const ((R : ℝ) ^ ((2 ^ k) ^ 2))).mono'
        (Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ =>
          (((continuous_const.mul continuous_id).pow (2 * p)).min continuous_const).measurable.comp
            (measurable_wickLimitRep mL hLm hn1 _ hM _)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, Finset.abs_prod]
          calc ∏ i : Fin (2 ^ k), |∏ j : Fin (2 ^ k), truncPow c p R (WR i j ω)|
              = ∏ i : Fin (2 ^ k), ∏ j : Fin (2 ^ k), |truncPow c p R (WR i j ω)| :=
                Finset.prod_congr rfl fun _ _ => Finset.abs_prod _ _
            _ ≤ ∏ _i : Fin (2 ^ k), ∏ _j : Fin (2 ^ k), (R : ℝ) :=
                Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
                  fun _ _ => Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun _ _ => abs_truncPow_le c p R _
            _ = (R : ℝ) ^ ((2 ^ k) ^ 2) := by simp [sq, pow_mul])
    rw [← ofReal_integral_eq_lintegral_ofReal hint_L (Eventually.of_forall fun _ => truncPow_nonneg _ _ _ _),
      ← ENNReal.ofReal_pow (integral_nonneg fun _ => truncPow_nonneg _ _ _ _)]
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_R
      (Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => truncPow_nonneg _ _ _ _)]
    refine lintegral_mono fun ω => ?_
    rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => truncPow_nonneg _ _ _ _]
    refine Finset.prod_le_prod' fun i _ => ?_
    rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => truncPow_nonneg _ _ _ _]
    exact Finset.prod_le_prod' fun j _ => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hWR_ineq : (∫⁻ ω, ENNReal.ofReal ((c * WR ⟨0, hL⟩ ⟨0, hL⟩ ω) ^ (2 * p)) ∂μ) ^ ((2 ^ k) ^ 2) ≤
      ∫⁻ ω, ∏ i : Fin (2 ^ k), ∏ j : Fin (2 ^ k), ENNReal.ofReal ((c * WR i j ω) ^ (2 * p)) ∂μ := by
    have hmono : Monotone fun R : ℕ => fun ω => ENNReal.ofReal (truncPow c p R (WR ⟨0, hL⟩ ⟨0, hL⟩ ω)) :=
      fun R₁ R₂ hle ω => ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hle))
    have hsup : (fun ω => ENNReal.ofReal ((c * WR ⟨0, hL⟩ ⟨0, hL⟩ ω) ^ (2 * p))) =
        fun ω => ⨆ R : ℕ, ENNReal.ofReal (truncPow c p R (WR ⟨0, hL⟩ ⟨0, hL⟩ ω)) := funext fun ω => by
      refine le_antisymm ?_ (iSup_le fun R => ENNReal.ofReal_le_ofReal (min_le_left _ _))
      obtain ⟨R, hR⟩ := exists_nat_gt ((c * WR ⟨0, hL⟩ ⟨0, hL⟩ ω) ^ (2 * p))
      exact le_iSup_of_le R (ENNReal.ofReal_le_ofReal (by unfold truncPow; rw [min_eq_left hR.le]))
    have hmeasR : ∀ R : ℕ, Measurable fun ω => ENNReal.ofReal (truncPow c p R (WR ⟨0, hL⟩ ⟨0, hL⟩ ω)) := fun R =>
      ENNReal.measurable_ofReal.comp
        ((((continuous_const.mul continuous_id).pow (2 * p)).min continuous_const).measurable.comp
          (measurable_wickLimitRep mL hLm hn1 _ hM _))
    rw [hsup, lintegral_iSup (f := fun R ω => ENNReal.ofReal (truncPow c p R (WR ⟨0, hL⟩ ⟨0, hL⟩ ω))) hmeasR hmono,
      ennreal_iSup_pow_nat (fun _ _ hle => lintegral_mono fun ω => hmono hle ω)]
    exact iSup_le hstepR
  have hW_WR : ∀ i j : Fin (2 ^ k), W i j =ᵐ[gffMeasure mL hLm] WR i j := fun i j =>
    (hW_ae i j).trans (wickLimitRep_ae_eq mL hLm hn1 (measurable_chessTile k hh_meas i j) hM _).symm
  have hL_eq : ∫⁻ ω, ENNReal.ofReal ((c * W ⟨0, hL⟩ ⟨0, hL⟩ ω) ^ (2 * p)) ∂μ =
      ∫⁻ ω, ENNReal.ofReal ((c * WR ⟨0, hL⟩ ⟨0, hL⟩ ω) ^ (2 * p)) ∂μ :=
    lintegral_congr_ae ((ae_torus_of_ae_gff hL hm hlam.le (hW_WR ⟨0, hL⟩ ⟨0, hL⟩)).mono fun ω hω => by dsimp only; rw [hω])
  have hR_eq : ∫⁻ ω, ∏ i : Fin (2 ^ k), ∏ j : Fin (2 ^ k), ENNReal.ofReal ((c * W i j ω) ^ (2 * p)) ∂μ =
      ∫⁻ ω, ∏ i : Fin (2 ^ k), ∏ j : Fin (2 ^ k), ENNReal.ofReal ((c * WR i j ω) ^ (2 * p)) ∂μ := by
    refine lintegral_congr_ae (ae_torus_of_ae_gff hL hm hlam.le ?_)
    filter_upwards [ae_all_iff.mpr fun q : Fin (2 ^ k) × Fin (2 ^ k) => hW_WR q.1 q.2] with ω hω
    exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by rw [hω (i, j)]
  change (∫⁻ ω, ENNReal.ofReal ((c * W ⟨0, hL⟩ ⟨0, hL⟩ ω) ^ (2 * p)) ∂μ) ^ ((2 ^ k) ^ 2) ≤ _
  rw [hL_eq, hR_eq]; exact hWR_ineq

/-! ### 3. Master Cauchy–Schwarz Reduction to Free GFF and `ℝ`-Valued Moment Bound -/

private lemma lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫⁻ ω, f ω ^ 2 ∂μ) * (∫⁻ ω, g ω ^ 2 ∂μ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  have h2 := pow_le_pow_left' h 2
  rw [mul_pow] at h2
  have hrp : ∀ u : α → ℝ≥0∞, ((∫⁻ ω, u ω ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ 2 = ∫⁻ ω, u ω ^ 2 ∂μ := fun u => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp only [Nat.cast_ofNat, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    exact lintegral_congr fun ω => ENNReal.rpow_two (u ω)
  simpa only [Pi.mul_apply, hrp] using h2

private lemma ennreal_pow_le_imp {a b : ℝ≥0∞} {N : ℕ} (hN : 0 < N) (h : a ^ N ≤ b ^ N) : a ≤ b := by
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : (a ^ N) ^ ((N : ℝ)⁻¹) ≤ (b ^ N) ^ ((N : ℝ)⁻¹) := ENNReal.rpow_le_rpow h (by positivity)
  simpa only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_inv_cancel₀ hN'.ne', ENNReal.rpow_one] using h1

/-- **Master Cauchy–Schwarz Reduction to Free GFF:**
combines the 2D product chessboard inequality with `1 ≤ Z_{T²_L}` and the quartic Nelson bound
to reduce `(∫⁻ (c * W_{0,0})^{2p} ∂μ_k)^{2 L²}` to a pure free-GFF product expectation. -/
theorem chessboard_wick_moment_le_gff (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) {p : ℕ} (hp : 1 ≤ p) (c : ℝ)
    {h : ℝ × ℝ → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M)
    (hh_s1 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.1 → h y = 0)
    (hh_s2 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.2 → h y = 0)
    (W : Fin (2 ^ k) → Fin (2 ^ k) → GFFSample → ℝ)
    (hW_meas : ∀ i j, Measurable (W i j))
    (hW_ae : ∀ i j, W i j =ᵐ[torusGFFMeasure (2 ^ k) Nat.one_le_two_pow m hm]
      (wickSmearedLimit (torusMass (2 ^ k) m) (by unfold torusMass; positivity) hn1
        (measurable_chessTile k hh_meas i j) hM (fun y _ => abs_chessTile_le k hM hh_bd i j y) : GFFSample → ℝ)) :
    let hL : 0 < 2 ^ k := by positivity
    (∫⁻ ω, ENNReal.ofReal ((c * W ⟨0, hL⟩ ⟨0, hL⟩ ω) ^ (2 * p)) ∂torusMeasure (2 ^ k) hL m hm lam hlam.le) ^ (2 * (2 ^ k) ^ 2) ≤
      ENNReal.ofReal (neuExpBound m (2 * lam) 0) ^ ((2 ^ k) ^ 2) *
        ∫⁻ ω, ∏ i : Fin (2 ^ k), ∏ j : Fin (2 ^ k),
          ENNReal.ofReal ((c * W i j ω) ^ (4 * p)) ∂torusGFFMeasure (2 ^ k) hL m hm := by
  intro hL
  have hLm : 0 < torusMass (2 ^ k) m := by unfold torusMass; positivity
  let μ := torusMeasure (2 ^ k) hL m hm lam hlam.le
  let ν := torusGFFMeasure (2 ^ k) hL m hm
  let P : GFFSample → ℝ≥0∞ := fun ω => ∏ i : Fin (2 ^ k), ∏ j : Fin (2 ^ k), ENNReal.ofReal ((c * W i j ω) ^ (2 * p))
  have hP_meas : Measurable P :=
    Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ =>
      ENNReal.measurable_ofReal.comp (((hW_meas i j).const_mul c).pow_const (2 * p))
  have hcb := chessboard_prod_wick_pow_unitCell k hm hlam hn1 hn3 hp c hh_meas hM hh_bd hh_s1 hh_s2 W hW_ae
  have hZ1 : 1 ≤ torusPartition (2 ^ k) hL m hm lam := one_le_torusPartition (2 ^ k) hL m hm hlam.le
  have hZinv : ENNReal.ofReal (phi4Partition (torusMass (2 ^ k) m) hLm (torusCoupling (2 ^ k) lam))⁻¹ ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hZ1)
  let dens : GFFSample → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (Real.exp (-torusCoupling (2 ^ k) lam * wickActionLimitRep (torusMass (2 ^ k) m) hLm ω))
  have hdens_meas : Measurable dens :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ((measurable_wickActionLimitRep _ _).const_mul _))
  have hP_le : ∫⁻ ω, P ω ∂μ ≤ ∫⁻ ω, dens ω * P ω ∂ν := by
    dsimp only [μ, ν, torusMeasure, torusGFFMeasure, phi4Measure]
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _ hdens_meas hP_meas]
    exact (mul_le_mul' hZinv le_rfl).trans (by simp only [one_mul, Pi.mul_apply]; rfl)
  have hcs := lintegral_mul_sq_le (μ := ν) hdens_meas.aemeasurable hP_meas.aemeasurable
  have hq2 := torus_nelson_quartic_cubic_le hL hm (by positivity : 0 < 2 * lam) 0 (g := fun _ => 0) measurable_const (fun _ _ => by norm_num)
  have hdens_sq : ∫⁻ ω, dens ω ^ 2 ∂ν ≤ ENNReal.ofReal (neuExpBound m (2 * lam) 0) ^ ((2 ^ k) ^ 2) := by
    have hrew : ∀ ω, dens ω ^ 2 = ENNReal.ofReal (Real.exp (-(torusCoupling (2 ^ k) (2 * lam) *
        wickActionLimitRep (torusMass (2 ^ k) m) hLm ω - 0 * ((2 ^ k : ℕ) : ℝ) ^ 2 *
        wickSmeared3LimitRep (torusMass (2 ^ k) m) hLm (g := fun _ => 0) measurable_const zero_le_one (fun _ _ => by norm_num) ω))) := fun ω => by
      dsimp only [dens]; rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2; unfold torusCoupling; push_cast; ring
    simp_rw [hrew]
    rw [← ofReal_integral_eq_lintegral_ofReal hq2.1 (Eventually.of_forall fun _ => (Real.exp_pos _).le),
      ← ENNReal.ofReal_pow (neuExpBound_pos m (2 * lam) 0).le]
    exact ENNReal.ofReal_le_ofReal hq2.2
  have hP_sq : ∀ ω, P ω ^ 2 = ∏ i : Fin (2 ^ k), ∏ j : Fin (2 ^ k), ENNReal.ofReal ((c * W i j ω) ^ (4 * p)) := fun ω => by
    dsimp only [P]; rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_; rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← ENNReal.ofReal_pow ((even_two_mul p).pow_nonneg _), ← pow_mul, show 2 * p * 2 = 4 * p by ring]
  rw [mul_comm 2 ((2 ^ k) ^ 2), pow_mul]
  calc ((∫⁻ ω, ENNReal.ofReal ((c * W ⟨0, hL⟩ ⟨0, hL⟩ ω) ^ (2 * p)) ∂μ) ^ ((2 ^ k) ^ 2)) ^ 2
      ≤ (∫⁻ ω, P ω ∂μ) ^ 2 := pow_le_pow_left' hcb 2
    _ ≤ (∫⁻ ω, dens ω * P ω ∂ν) ^ 2 := pow_le_pow_left' hP_le 2
    _ ≤ (∫⁻ ω, dens ω ^ 2 ∂ν) * (∫⁻ ω, P ω ^ 2 ∂ν) := hcs
    _ ≤ ENNReal.ofReal (neuExpBound m (2 * lam) 0) ^ ((2 ^ k) ^ 2) *
          ∫⁻ ω, ∏ i : Fin (2 ^ k), ∏ j : Fin (2 ^ k), ENNReal.ofReal ((c * W i j ω) ^ (4 * p)) ∂ν := by
        simp_rw [hP_sq]; exact mul_le_mul' hdens_sq le_rfl

/-- **`ℝ`-Valued Interacting Moment Bound from an Area-Extensive Free-GFF Bound:**
if `∫⁻ ∏_{i,j} (c * W_{i,j})^{4p} ∂ν_k ≤ ENNReal.ofReal (B^{(2^k)^2})`, then
`(c * W_{0,0})^{2p}` is integrable under `torusMeasure` with expectation at most
`√(neuExpBound m (2 * lam) 0 * B)`. -/
theorem chessboard_wick_moment_integrable_and_le (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) {p : ℕ} (hp : 1 ≤ p) (c : ℝ)
    {h : ℝ × ℝ → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M)
    (hh_s1 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.1 → h y = 0)
    (hh_s2 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.2 → h y = 0)
    (W : Fin (2 ^ k) → Fin (2 ^ k) → GFFSample → ℝ)
    (hW_meas : ∀ i j, Measurable (W i j))
    (hW_ae : ∀ i j, W i j =ᵐ[torusGFFMeasure (2 ^ k) Nat.one_le_two_pow m hm]
      (wickSmearedLimit (torusMass (2 ^ k) m) (by unfold torusMass; positivity) hn1
        (measurable_chessTile k hh_meas i j) hM (fun y _ => abs_chessTile_le k hM hh_bd i j y) : GFFSample → ℝ))
    {B : ℝ} (hB : 0 ≤ B)
    (hGFF : ∫⁻ ω, ∏ i : Fin (2 ^ k), ∏ j : Fin (2 ^ k),
      ENNReal.ofReal ((c * W i j ω) ^ (4 * p)) ∂torusGFFMeasure (2 ^ k) Nat.one_le_two_pow m hm ≤
      ENNReal.ofReal (B ^ ((2 ^ k) ^ 2))) :
    let hL : 0 < 2 ^ k := by positivity
    Integrable (fun ω => (c * W ⟨0, hL⟩ ⟨0, hL⟩ ω) ^ (2 * p)) (torusMeasure (2 ^ k) hL m hm lam hlam.le) ∧
      ∫ ω, (c * W ⟨0, hL⟩ ⟨0, hL⟩ ω) ^ (2 * p) ∂torusMeasure (2 ^ k) hL m hm lam hlam.le ≤
        Real.sqrt (neuExpBound m (2 * lam) 0 * B) := by
  intro hL
  let μ := torusMeasure (2 ^ k) hL m hm lam hlam.le
  set E : ℝ := neuExpBound m (2 * lam) 0
  have hE : 0 ≤ E := (neuExpBound_pos m (2 * lam) 0).le
  have hpow := (chessboard_wick_moment_le_gff k hm hlam hn1 hn3 hp c hh_meas hM hh_bd hh_s1 hh_s2 W hW_meas hW_ae).trans
    (mul_le_mul' le_rfl hGFF)
  have hrhs : ENNReal.ofReal E ^ ((2 ^ k) ^ 2) * ENNReal.ofReal (B ^ ((2 ^ k) ^ 2)) =
      ENNReal.ofReal (Real.sqrt (E * B)) ^ (2 * (2 ^ k) ^ 2) := by
    rw [ENNReal.ofReal_pow hB, ← mul_pow, ← ENNReal.ofReal_mul hE, pow_mul,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg hE hB)]
  have hlint : ∫⁻ ω, ENNReal.ofReal ((c * W ⟨0, hL⟩ ⟨0, hL⟩ ω) ^ (2 * p)) ∂μ ≤
      ENNReal.ofReal (Real.sqrt (E * B)) :=
    ennreal_pow_le_imp (by positivity : 0 < 2 * (2 ^ k) ^ 2) (hpow.trans_eq hrhs)
  have hint : Integrable (fun ω => (c * W ⟨0, hL⟩ ⟨0, hL⟩ ω) ^ (2 * p)) μ := by
    refine ⟨(((hW_meas ⟨0, hL⟩ ⟨0, hL⟩).const_mul c).pow_const (2 * p)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [show ∫⁻ ω, ‖(c * W ⟨0, hL⟩ ⟨0, hL⟩ ω) ^ (2 * p)‖ₑ ∂μ =
        ∫⁻ ω, ENNReal.ofReal ((c * W ⟨0, hL⟩ ⟨0, hL⟩ ω) ^ (2 * p)) ∂μ from
      lintegral_congr fun _ => Real.enorm_eq_ofReal ((even_two_mul p).pow_nonneg _)]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => (even_two_mul p).pow_nonneg _)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hlint

end

end EverythingIsALie.Bridge.Phi42D
