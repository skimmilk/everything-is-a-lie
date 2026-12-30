/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.DoubleWellExpBound
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.UniformBounds

/-!
# Mass-Independence of `phiSmeared` and Volume-Uniform Exponential Bounds on `[-R, R]²`

Transfers the 2D rescaled exponential chessboard bound (`dw_chessboard_exp_phi_unitCell`) to the
continuum double-well `φ⁴₂` measure `doubleWellMeasure (2^k) m lam σ` on `T²_{2^k}` for all
`σ ≥ dwRescaleThreshold hm hlam`:

1. `phiSmeared_mass_ae_eq`: if `μ = dwMeasure m₁ ... = dwMeasure m₂ ...`, then
   `phiSmeared m₁ f =ᵐ[μ] phiSmeared m₂ f`.
2. `dwRescaleThreshold`: threshold `σ₀(m, lam) ≥ 2` from `doubleWellMeasure_rescaled`.
3. `doubleWell_exp_phiTorus_uniform_le`: `k`-independent exponential bound on `[-R, R]²` via
   dyadic dilation `f_M(z) = f(z/M)` (where the cell-count factor `M²` cancels the Jacobian `M⁻²`).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Mass-Independence of `phiSmeared` under Equivalent `dwMeasure` Representations -/

private lemma exists_subseq_tendsto_ae_of_tendsto_Lp {ν : Measure GFFSample} [IsProbabilityMeasure ν]
    {u : ℕ → GFFSample → ℝ} {g : GFFSample → ℝ}
    (hu_lp : ∀ K, MemLp (u K) 2 ν) (hg_lp : MemLp g 2 ν)
    (htend : Tendsto (fun K => (hu_lp K).toLp (u K)) atTop (nhds (hg_lp.toLp g))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂ν, Tendsto (fun j => u (φ j) ω) atTop (nhds (g ω)) := by
  have hnorm : ∀ j : ℕ, ∃ N : ℕ, ∀ K ≥ N, ‖(hu_lp K).toLp (u K) - hg_lp.toLp g‖ ≤ (1 / 2 : ℝ) ^ j := fun j => by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ((1 / 2 : ℝ) ^ j) (by positivity)
    exact ⟨N, fun K hK => by rw [← dist_eq_norm]; exact (hN K hK).le⟩
  choose N hN using hnorm
  let φ : ℕ → ℕ := Nat.rec (N 0) fun j prev => max (prev + 1) (N (j + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφ_ge : ∀ j, N j ≤ φ j := fun j => by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  have hterm : ∀ j, ∫⁻ ω, ENNReal.ofReal ((u (φ j) ω - g ω) ^ 2) ∂ν ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ j) := fun j => by
    have hdiff : MemLp (fun ω => u (φ j) ω - g ω) 2 ν := (hu_lp (φ j)).sub hg_lp
    have hsq_int : Integrable (fun ω => (u (φ j) ω - g ω) ^ 2) ν :=
      (memLp_two_iff_integrable_sq hdiff.aestronglyMeasurable).mp hdiff
    rw [← ofReal_integral_eq_lintegral_ofReal hsq_int (Eventually.of_forall fun _ => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : ∫ ω, (u (φ j) ω - g ω) ^ 2 ∂ν = ‖(hu_lp (φ j)).toLp (u (φ j)) - hg_lp.toLp g‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hu_lp (φ j)).coeFn_toLp, hg_lp.coeFn_toLp,
        Lp.coeFn_sub ((hu_lp (φ j)).toLp (u (φ j))) (hg_lp.toLp g)] with ω h1 h2 h3
      rw [RCLike.inner_apply, conj_trivial, h3, Pi.sub_apply, h1, h2, sq]
    rw [heq]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hN j (φ j) (hφ_ge j)) 2
    refine h1.trans_eq ?_
    rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
  have hterm_aem : ∀ j, AEMeasurable (fun ω => ENNReal.ofReal ((u (φ j) ω - g ω) ^ 2)) ν := fun j =>
    ENNReal.measurable_ofReal.comp_aemeasurable (((((hu_lp (φ j)).sub hg_lp).aestronglyMeasurable).aemeasurable).pow_const 2)
  have hsum_fin : ∫⁻ ω, ∑' j, ENNReal.ofReal ((u (φ j) ω - g ω) ^ 2) ∂ν ≠ ⊤ := by
    rw [lintegral_tsum hterm_aem]
    refine ne_of_lt ((ENNReal.tsum_le_tsum hterm).trans_lt ?_)
    have hgs : Summable (fun j : ℕ => (1 / 4 : ℝ) ^ j) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hgs]
    exact ENNReal.ofReal_lt_top
  refine ⟨φ, hφ_mono, (ae_lt_top' (AEMeasurable.tsum hterm_aem) hsum_fin).mono fun ω hω => ?_⟩
  have hsum_real : Summable (fun j => (u (φ j) ω - g ω) ^ 2) :=
    (ENNReal.summable_toReal (ne_of_lt hω)).congr fun j => ENNReal.toReal_ofReal (sq_nonneg _)
  have hsq0 : Tendsto (fun j => (u (φ j) ω - g ω) ^ 2) atTop (nhds 0) := hsum_real.tendsto_atTop_zero
  have habs0 : Tendsto (fun j => |u (φ j) ω - g ω|) atTop (nhds 0) := by
    have h1 : Tendsto (fun j => Real.sqrt ((u (φ j) ω - g ω) ^ 2)) atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at h1
    exact h1.congr fun j => Real.sqrt_sq_eq_abs _
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp habs0 ε hε
  exact ⟨K, fun j hj => by simpa [Real.dist_eq, abs_abs] using hK j hj⟩

/-- If the same measure `μ` admits two `dwMeasure` representations at masses `m₁` and `m₂`, then
`phiSmeared m₁ f =ᵐ[μ] phiSmeared m₂ f` for every bounded measurable `f` on `unitSquare`. -/
theorem phiSmeared_mass_ae_eq {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (b₁ c₁ b₂ c₂ : ℝ)
    (hμ : dwMeasure m₁ hm₁ lam₁ hlam₁ b₁ c₁ = dwMeasure m₂ hm₂ lam₂ hlam₂ b₂ c₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ y ∈ unitSquare, |f y| ≤ M) :
    phiSmeared m₁ hm₁ hf_meas hM hf_bd =ᵐ[dwMeasure m₁ hm₁ lam₁ hlam₁ b₁ c₁]
      phiSmeared m₂ hm₂ hf_meas hM hf_bd := by
  let μ := dwMeasure m₁ hm₁ lam₁ hlam₁ b₁ c₁
  have hlp1 := fun K => memLp_wickSmeared m₁ hm₁ K 1 hf_meas hM hf_bd 2 (by simp)
  have hglp1 : MemLp (phiSmeared m₁ hm₁ hf_meas hM hf_bd) 2 (gffMeasure m₁ hm₁) :=
    (Lp.memLp (wickSmearedLimit m₁ hm₁ le_rfl hf_meas hM hf_bd)).ae_eq (phiSmeared_ae_eq m₁ hm₁ hf_meas hM hf_bd).symm
  have hglp1_eq : hglp1.toLp (phiSmeared m₁ hm₁ hf_meas hM hf_bd) = wickSmearedLimit m₁ hm₁ le_rfl hf_meas hM hf_bd :=
    Lp.ext (hglp1.coeFn_toLp.trans (phiSmeared_ae_eq m₁ hm₁ hf_meas hM hf_bd))
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := exists_subseq_tendsto_ae_of_tendsto_Lp
    hlp1 hglp1 (hglp1_eq ▸ tendsto_wickSmearedLp m₁ hm₁ le_rfl hf_meas hM hf_bd)
  have hlp2 := fun j => memLp_wickSmeared m₂ hm₂ (φ j) 1 hf_meas hM hf_bd 2 (by simp)
  have hglp2 : MemLp (phiSmeared m₂ hm₂ hf_meas hM hf_bd) 2 (gffMeasure m₂ hm₂) :=
    (Lp.memLp (wickSmearedLimit m₂ hm₂ le_rfl hf_meas hM hf_bd)).ae_eq (phiSmeared_ae_eq m₂ hm₂ hf_meas hM hf_bd).symm
  have hglp2_eq : hglp2.toLp (phiSmeared m₂ hm₂ hf_meas hM hf_bd) = wickSmearedLimit m₂ hm₂ le_rfl hf_meas hM hf_bd :=
    Lp.ext (hglp2.coeFn_toLp.trans (phiSmeared_ae_eq m₂ hm₂ hf_meas hM hf_bd))
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := exists_subseq_tendsto_ae_of_tendsto_Lp
    hlp2 hglp2 (hglp2_eq ▸ (tendsto_wickSmearedLp m₂ hm₂ le_rfl hf_meas hM hf_bd).comp hφ_mono.tendsto_atTop)
  have h1_μ : ∀ᵐ ω ∂μ, Tendsto (fun j => wickSmeared m₁ (φ j) 1 f ω) atTop
      (nhds (phiSmeared m₁ hm₁ hf_meas hM hf_bd ω)) := ae_dw_of_ae_gff hm₁ hlam₁ hφ_ae
  have h2_μ : ∀ᵐ ω ∂μ, Tendsto (fun i => wickSmeared m₂ (φ (ψ i)) 1 f ω) atTop
      (nhds (phiSmeared m₂ hm₂ hf_meas hM hf_bd ω)) := by
    change ∀ᵐ ω ∂dwMeasure m₁ hm₁ lam₁ hlam₁ b₁ c₁, _; rw [hμ]; exact ae_dw_of_ae_gff hm₂ hlam₂ hψ_ae
  filter_upwards [h1_μ, h2_μ] with ω h1 h2
  have hsame : ∀ i, wickSmeared m₂ (φ (ψ i)) 1 f ω = wickSmeared m₁ (φ (ψ i)) 1 f ω := fun i => by
    unfold wickSmeared; simp only [wickPoly_one]
  exact tendsto_nhds_unique (h1.comp hψ_mono.tendsto_atTop) (h2.congr hsame)

/-! ### 2. Volume-Uniform Exponential Bound for `doubleWellMeasure (2^k)` on `[-R, R]²` -/

/-- Threshold `σ₀(m, lam) ≥ 2` above which `doubleWellMeasure` admits the dyadic rescaling onto
`m₀ = 1/32` with `a ∈ (1/2, 2]`, `b̃ ∈ [a, a + 1/1024]`, and the partition lower bound. -/
def dwRescaleThreshold {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) : ℝ :=
  Classical.choose (doubleWellMeasure_rescaled hm hlam)

theorem dwRescaleThreshold_ge_two {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    2 ≤ dwRescaleThreshold hm hlam :=
  (Classical.choose_spec (doubleWellMeasure_rescaled hm hlam)).1

theorem dwRescaleThreshold_spec {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) {σ : ℝ}
    (hσ : dwRescaleThreshold hm hlam ≤ σ) :
    ∃ r : ℕ,
      let M : ℕ := 2 ^ r
      let a : ℝ := 2 * lam * σ ^ 2 / (M : ℝ) ^ 2
      let lamTilde : ℝ := lam / (M : ℝ) ^ 2
      let cTilde : ℝ := a * σ ^ 2 / 2
      (1 / 2 < a ∧ a ≤ 2) ∧ (0 < lamTilde ∧ lamTilde ≤ 1 / σ ^ 2) ∧
      ∀ {L : ℕ} (hL : 1 ≤ L),
        let N : ℕ := M * L
        let δ := gffVarDiff (torusMass L m) (torusMass N dwRescaleMass)
        let bTilde : ℝ := a + 1 / 2048 + (6 * lamTilde * δ - (m / (M : ℝ)) ^ 2 / 2)
        (a ≤ bTilde ∧ bTilde ≤ a + 1 / 1024) ∧
        (∀ (hNm0 : 0 < torusMass N dwRescaleMass) (hlamN : 0 < (N : ℝ) ^ 2 * lamTilde),
          doubleWellMeasure L hL m hm lam hlam σ =
            dwMeasure (torusMass N dwRescaleMass) hNm0 ((N : ℝ) ^ 2 * lamTilde) hlamN
              ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde)) ∧
        Real.exp (-((N : ℝ) ^ 2 * (m ^ 2 / (2 * lam)))) ≤
          dwPartition (torusMass N dwRescaleMass) (torusMass_pos (Nat.mul_pos (Nat.two_pow_pos r) hL) dwRescaleMass_pos)
            ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) :=
  (Classical.choose_spec (doubleWellMeasure_rescaled hm hlam)).2 hσ

private lemma lintegral_exp_sum_le_avg_dw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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

private def dwCellBox (R : ℕ) (q : Fin (2 * R) × Fin (2 * R)) : Set (ℝ × ℝ) :=
  Set.Ico ((q.1.1 : ℝ) - (R : ℝ)) ((q.1.1 : ℝ) - (R : ℝ) + 1) ×ˢ
  Set.Ico ((q.2.1 : ℝ) - (R : ℝ)) ((q.2.1 : ℝ) - (R : ℝ) + 1)

private def dwCellRestrict (R : ℕ) (f : ℝ × ℝ → ℝ) (q : Fin (2 * R) × Fin (2 * R)) : ℝ × ℝ → ℝ :=
  Set.indicator (dwCellBox R q) f

private lemma measurable_dwCellRestrict (R : ℕ) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (q : Fin (2 * R) × Fin (2 * R)) : Measurable (dwCellRestrict R f q) :=
  hf.indicator (measurableSet_Ico.prod measurableSet_Ico)

private lemma abs_dwCellRestrict_le (R : ℕ) {f : ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf_bd : ∀ x, |f x| ≤ B) (q : Fin (2 * R) × Fin (2 * R)) (x : ℝ × ℝ) :
    |dwCellRestrict R f q x| ≤ B := by
  unfold dwCellRestrict; by_cases hx : x ∈ dwCellBox R q
  · rw [Set.indicator_of_mem hx]; exact hf_bd x
  · rw [Set.indicator_of_notMem hx, abs_zero]; exact hB

private lemma sum_dwCellRestrict (R : ℕ) {f : ℝ × ℝ → ℝ}
    (hf_supp : ∀ x : ℝ × ℝ, (x.1 < -(R : ℝ) ∨ (R : ℝ) ≤ x.1 ∨ x.2 < -(R : ℝ) ∨ (R : ℝ) ≤ x.2) → f x = 0)
    (x : ℝ × ℝ) : f x = ∑ q : Fin (2 * R) × Fin (2 * R), dwCellRestrict R f q x := by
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
    have hmem : x ∈ dwCellBox R q₀ := by
      have h1 : (q₀.1.1 : ℝ) = (⌊x.1 + (R : ℝ)⌋ : ℝ) := by dsimp [q₀]; exact_mod_cast Int.toNat_of_nonneg hi_nn
      have h2 : (q₀.2.1 : ℝ) = (⌊x.2 + (R : ℝ)⌋ : ℝ) := by dsimp [q₀]; exact_mod_cast Int.toNat_of_nonneg hj_nn
      exact ⟨⟨by linarith [Int.floor_le (x.1 + (R : ℝ))], by linarith [Int.lt_floor_add_one (x.1 + (R : ℝ))]⟩,
             ⟨by linarith [Int.floor_le (x.2 + (R : ℝ))], by linarith [Int.lt_floor_add_one (x.2 + (R : ℝ))]⟩⟩
    rw [Finset.sum_eq_single q₀ (fun q _ hq => by
      unfold dwCellRestrict; rw [Set.indicator_of_notMem]; intro hmq; apply hq; ext
      · have ha : (q.1.1 : ℤ) < (q₀.1.1 : ℤ) + 1 := by exact_mod_cast (by linarith [hmem.1.2, hmq.1.1] : (q.1.1 : ℝ) < (q₀.1.1 : ℝ) + 1)
        have hb : (q₀.1.1 : ℤ) < (q.1.1 : ℤ) + 1 := by exact_mod_cast (by linarith [hmem.1.1, hmq.1.2] : (q₀.1.1 : ℝ) < (q.1.1 : ℝ) + 1)
        omega
      · have ha : (q.2.1 : ℤ) < (q₀.2.1 : ℤ) + 1 := by exact_mod_cast (by linarith [hmem.2.2, hmq.2.1] : (q.2.1 : ℝ) < (q₀.2.1 : ℝ) + 1)
        have hb : (q₀.2.1 : ℤ) < (q.2.1 : ℤ) + 1 := by exact_mod_cast (by linarith [hmem.2.1, hmq.2.2] : (q₀.2.1 : ℝ) < (q.2.1 : ℝ) + 1)
        omega) (fun h => absurd (Finset.mem_univ _) h)]
    unfold dwCellRestrict; rw [Set.indicator_of_mem hmem]
  · push Not at hx
    have hf0 : f x = 0 := hf_supp x (by
      by_cases h1 : x.1 < -(R : ℝ); · exact Or.inl h1
      · push Not at h1; by_cases h2 : (R : ℝ) ≤ x.1; · exact Or.inr (Or.inl h2)
        · push Not at h2; by_cases h3 : x.2 < -(R : ℝ); · exact Or.inr (Or.inr (Or.inl h3))
          · push Not at h3; exact Or.inr (Or.inr (Or.inr (hx h1 h2 h3))))
    rw [hf0]; symm; refine Finset.sum_eq_zero fun q _ => ?_
    unfold dwCellRestrict; rw [Set.indicator_of_notMem]; intro hm
    have hq1 : (q.1.1 : ℝ) + 1 ≤ (2 * R : ℝ) := by exact_mod_cast q.1.isLt
    have hq2 : (q.2.1 : ℝ) + 1 ≤ (2 * R : ℝ) := by exact_mod_cast q.2.isLt
    linarith [hx (by linarith [hm.1.1, Nat.cast_nonneg (α := ℝ) q.1.1]) (by linarith [hm.1.2])
      (by linarith [hm.2.1, Nat.cast_nonneg (α := ℝ) q.2.1]), hm.2.2]

private lemma torusEmbed_dwCellRestrict_shift (N Rm : ℕ) (hN : 2 * Rm + 2 ≤ N)
    (q : Fin (2 * Rm) × Fin (2 * Rm)) (f : ℝ × ℝ → ℝ) :
    let a : ℝ × ℝ := (((q.1.1 : ℤ) - (Rm : ℤ) : ℝ) / (N : ℝ), ((q.2.1 : ℤ) - (Rm : ℤ) : ℝ) / (N : ℝ))
    (∀ y' ∈ unitSquare, y'.1 < 1 → (N : ℝ)⁻¹ < y'.1 →
      torusEmbed N (dwCellRestrict Rm f q) (fractPt (y'.1 + a.1, y'.2 + a.2)) = 0) ∧
    (∀ y' ∈ unitSquare, y'.2 < 1 → (N : ℝ)⁻¹ < y'.2 →
      torusEmbed N (dwCellRestrict Rm f q) (fractPt (y'.1 + a.1, y'.2 + a.2)) = 0) := by
  intro a
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1d : ∀ (idx : Fin (2 * Rm)) (t : ℝ), t ∈ Set.Ico (0 : ℝ) 1 → (N : ℝ)⁻¹ < t →
      let c : ℝ := ((idx.1 : ℤ) - (Rm : ℤ) : ℝ) / (N : ℝ)
      let u := Int.fract (t + c)
      let x := if u ≤ 1 / 2 then (N : ℝ) * u else (N : ℝ) * (u - 1)
      x ∉ Set.Ico ((idx.1 : ℝ) - (Rm : ℝ)) ((idx.1 : ℝ) - (Rm : ℝ) + 1) := fun idx t ht hgt => by
    intro c u x hx
    have hx_mod : ∃ z : ℤ, x = (N : ℝ) * (t + c + (z : ℝ)) := by
      dsimp only [x, u]; split_ifs
      · exact ⟨-⌊t + c⌋, by rw [Int.fract]; push_cast; ring⟩
      · exact ⟨-⌊t + c⌋ - 1, by rw [Int.fract]; push_cast; ring⟩
    obtain ⟨z, hz⟩ := hx_mod
    have hc_mul : (N : ℝ) * c = (idx.1 : ℝ) - (Rm : ℝ) := by dsimp only [c]; push_cast; field_simp [hNpos.ne']
    have hdiff : (N : ℝ) * t + (N : ℝ) * (z : ℝ) = x - ((idx.1 : ℝ) - (Rm : ℝ)) := by rw [hz]; linear_combination -hc_mul
    have hNt_gt : 1 < (N : ℝ) * t := by rwa [inv_lt_iff_one_lt_mul₀' hNpos] at hgt
    have hNt_lt : (N : ℝ) * t < (N : ℝ) := by nlinarith [ht.2]
    have hbd1 : 0 ≤ (N : ℝ) * t + (N : ℝ) * (z : ℝ) := by linarith [hx.1]
    have hbd2 : (N : ℝ) * t + (N : ℝ) * (z : ℝ) < 1 := by linarith [hx.2]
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
  exact ⟨fun y' hy' hlt hgt => by unfold torusEmbed dwCellRestrict; rw [Set.indicator_of_notMem]; intro h; exact h1d q.1 y'.1 ⟨hy'.1.1, hlt⟩ hgt h.1,
         fun y' hy' hlt hgt => by unfold torusEmbed dwCellRestrict; rw [Set.indicator_of_notMem]; intro h; exact h1d q.2 y'.2 ⟨hy'.2.1, hlt⟩ hgt h.2⟩

private lemma openUnitSquare_ae_mem_dw :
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

/-- Explicit `k`-independent exponential bound constant for `phiTorus k hm f` on `[-R, R]²`
under `doubleWellMeasure (2^k) m lam σ`. -/
def dwExpBoundConst (m lam σ : ℝ) (R : ℕ) (B : ℝ) : ℝ :=
  Real.exp (m ^ 2 / (2 * lam)) * Real.sqrt neuDwNelsonConst *
    Real.exp ((1 / 600 : ℝ) * σ ^ 2) * Real.exp ((((2 * R) ^ 2 : ℝ) * B / dwRescaleMass) ^ 2)

theorem dwExpBoundConst_pos (m lam σ : ℝ) (R : ℕ) (B : ℝ) : 0 < dwExpBoundConst m lam σ R B := by
  unfold dwExpBoundConst
  exact mul_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr neuDwNelsonConst_pos)) (Real.exp_pos _)) (Real.exp_pos _)

/-- **Volume-Uniform Exponential `φ`-Bound for Double-Well `φ⁴₂` on `[-R, R]²`:**
for every `m > 0`, `lam > 0`, `σ ≥ dwRescaleThreshold hm hlam`, `R ≥ 1`, `k` with `2 * R + 2 ≤ 2^k`,
and every bounded measurable `f : ℝ × ℝ → ℝ` supported in `[-R, R)²` with `|f| ≤ B`,
`∫ exp (phiTorus k hm f) ∂doubleWellMeasure (2^k) ≤ dwExpBoundConst m lam σ R B`,
strictly independent of `k`. -/
theorem doubleWell_exp_phiTorus_uniform_le {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam) (hσ : dwRescaleThreshold hm hlam ≤ σ)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hf_bd : ∀ x, |f x| ≤ B)
    (hf_supp : ∀ x : ℝ × ℝ, (x.1 < -(R : ℝ) ∨ (R : ℝ) ≤ x.1 ∨ x.2 < -(R : ℝ) ∨ (R : ℝ) ≤ x.2) → f x = 0) :
    let μ := doubleWellMeasure (2 ^ k) Nat.one_le_two_pow m hm lam hlam σ
    Integrable (fun ω => Real.exp (phiTorus k hm hf_meas hB hf_bd ω)) μ ∧
      ∫ ω, Real.exp (phiTorus k hm hf_meas hB hf_bd ω) ∂μ ≤ dwExpBoundConst m lam σ R B := by
  intro μ
  have hσ2 : 2 ≤ σ := (dwRescaleThreshold_ge_two hm hlam).trans hσ
  obtain ⟨r, ⟨ha_lo, ha_hi⟩, ⟨hlamT_pos, _⟩, hforL⟩ := dwRescaleThreshold_spec hm hlam hσ
  obtain ⟨⟨hb_lo, hb_hi⟩, hmeas_eq, hZ⟩ := hforL Nat.one_le_two_pow
  let M : ℕ := 2 ^ r
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let N : ℕ := 2 ^ (r + k)
  have hN_eq : N = M * 2 ^ k := by dsimp [N, M]; rw [pow_add]
  have hNm0 : 0 < torusMass N dwRescaleMass := torusMass_pos Nat.one_le_two_pow dwRescaleMass_pos
  set a : ℝ := 2 * lam * σ ^ 2 / (M : ℝ) ^ 2
  set lamTilde : ℝ := lam / (M : ℝ) ^ 2
  set δ := gffVarDiff (torusMass (2 ^ k) m) (torusMass (M * 2 ^ k) dwRescaleMass)
  set bTilde : ℝ := a + 1 / 2048 + (6 * lamTilde * δ - (m / (M : ℝ)) ^ 2 / 2)
  set cTilde : ℝ := a * σ ^ 2 / 2
  have hlamT_eq : lamTilde = a / (2 * σ ^ 2) := by dsimp [lamTilde, a]; field_simp [(by linarith : σ ≠ 0)]
  have hlamN : 0 < (N : ℝ) ^ 2 * (a / (2 * σ ^ 2)) := by positivity
  have hpow_rk : (2 ^ (r + k) : ℕ) = 2 ^ r * 2 ^ k := pow_add 2 r k
  have hμ_eq : μ = dwMeasure (torusMass N dwRescaleMass) hNm0 ((N : ℝ) ^ 2 * (a / (2 * σ ^ 2))) hlamN
      ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) := by
    have h1 := hmeas_eq (torusMass_pos (Nat.mul_pos (Nat.two_pow_pos r) Nat.one_le_two_pow) dwRescaleMass_pos) (by positivity)
    dsimp only [N]; simp only [hpow_rk, ← hlamT_eq]; exact h1
  have hZ' : Real.exp (-(((2 ^ (r + k) : ℕ) : ℝ) ^ 2 * (m ^ 2 / (2 * lam)))) ≤
      dwPartition (torusMass (2 ^ (r + k)) dwRescaleMass) (torusMass_pos Nat.one_le_two_pow dwRescaleMass_pos)
        (((2 ^ (r + k) : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2))) (((2 ^ (r + k) : ℕ) : ℝ) ^ 2 * bTilde)
        (((2 ^ (r + k) : ℕ) : ℝ) ^ 2 * (a * σ ^ 2 / 2)) := by
    simp only [hpow_rk, ← hlamT_eq]; exact hZ
  let Rm : ℕ := M * R
  have hRm_pos : 1 ≤ Rm := Nat.mul_pos (Nat.two_pow_pos r) hR
  have hN_ge : 2 * Rm + 2 ≤ N := by
    have hM1 : 1 ≤ M := Nat.two_pow_pos r
    dsimp only [Rm]; rw [hN_eq]
    calc 2 * (M * R) + 2 ≤ 2 * (M * R) + 2 * M := by omega
      _ = M * (2 * R + 2) := by ring
      _ ≤ M * 2 ^ k := Nat.mul_le_mul_left M hk
  let fM : ℝ × ℝ → ℝ := fun z => f (z.1 / (M : ℝ), z.2 / (M : ℝ))
  have hfM_m : Measurable fM := hf_meas.comp ((measurable_fst.div_const _).prodMk (measurable_snd.div_const _))
  have hfM_bd : ∀ z, |fM z| ≤ B := fun z => hf_bd _
  have hfM_supp : ∀ z : ℝ × ℝ, (z.1 < -(Rm : ℝ) ∨ (Rm : ℝ) ≤ z.1 ∨ z.2 < -(Rm : ℝ) ∨ (Rm : ℝ) ≤ z.2) → fM z = 0 := fun z hz => by
    apply hf_supp; dsimp only [Rm] at hz; push_cast at hz
    rcases hz with h1 | h2 | h3 | h4
    · exact Or.inl ((div_lt_iff₀ hM_pos).mpr (by linarith))
    · exact Or.inr (Or.inl ((le_div_iff₀ hM_pos).mpr (by linarith)))
    · exact Or.inr (Or.inr (Or.inl ((div_lt_iff₀ hM_pos).mpr (by linarith))))
    · exact Or.inr (Or.inr (Or.inr ((le_div_iff₀ hM_pos).mpr (by linarith))))
  have htemb_eq : ∀ y : ℝ × ℝ, torusEmbed N fM y = torusEmbed (2 ^ k) f y := fun y => by
    unfold torusEmbed; dsimp only [fM]; congr 1; apply Prod.ext
    · split_ifs <;> · rw [hN_eq]; push_cast; field_simp [hM_pos.ne']
    · split_ifs <;> · rw [hN_eq]; push_cast; field_simp [hM_pos.ne']
  let cL : ℝ := ((2 ^ k : ℕ) : ℝ) ^ 2
  have hcL : 0 ≤ cL := sq_nonneg _
  have hphi_mass : phiTorus k hm hf_meas hB hf_bd =ᵐ[μ]
      phiSmeared (torusMass N dwRescaleMass) hNm0 ((measurable_torusEmbed N hfM_m).const_mul cL) (mul_nonneg hcL hB)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le N hfM_bd y) hcL) := by
    have h1 := phiSmeared_mass_ae_eq (torusMass_pos Nat.one_le_two_pow hm) hNm0
      (by unfold torusCoupling; positivity : 0 < torusCoupling (2 ^ k) lam) hlamN _ _ _ _
      (by change doubleWellMeasure (2 ^ k) Nat.one_le_two_pow m hm lam hlam σ = _; exact hμ_eq)
      ((measurable_torusEmbed (2 ^ k) hf_meas).const_mul cL) (mul_nonneg hcL hB)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ hf_bd y) hcL)
    have h2 : phiSmeared (torusMass N dwRescaleMass) hNm0 ((measurable_torusEmbed (2 ^ k) hf_meas).const_mul cL) (mul_nonneg hcL hB)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ hf_bd y) hcL) =ᵐ[μ]
      phiSmeared (torusMass N dwRescaleMass) hNm0 ((measurable_torusEmbed N hfM_m).const_mul cL) (mul_nonneg hcL hB)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le N hfM_bd y) hcL) := by
      rw [hμ_eq]; refine ae_dw_of_ae_gff hNm0 hlamN ?_
      have hlim := wickSmearedLimit_ae_eq_of_ae_test hNm0 le_rfl
        ((measurable_torusEmbed (2 ^ k) hf_meas).const_mul cL) ((measurable_torusEmbed N hfM_m).const_mul cL)
        (mul_nonneg hcL hB) (mul_nonneg hcL hB)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ hf_bd y) hcL)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le N hfM_bd y) hcL)
        (Eventually.of_forall fun y => by dsimp only; rw [htemb_eq y])
      filter_upwards [phiSmeared_ae_eq _ hNm0 ((measurable_torusEmbed (2 ^ k) hf_meas).const_mul cL) _ _,
        phiSmeared_ae_eq _ hNm0 ((measurable_torusEmbed N hfM_m).const_mul cL) _ _] with ω a1 a2
      rw [a1, hlim, ← a2]
    exact h1.trans h2
  let Q : Type := Fin (2 * Rm) × Fin (2 * Rm)
  have : Nonempty Q := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hcard : Fintype.card Q = (2 * Rm) ^ 2 := by simp [Q, sq]
  have hcardR : (Fintype.card Q : ℝ) = ((2 * Rm) ^ 2 : ℝ) := by rw [hcard]; push_cast; rfl
  let fq : Q → ℝ × ℝ → ℝ := dwCellRestrict Rm fM
  have hfq_m : ∀ q, Measurable (fq q) := measurable_dwCellRestrict Rm hfM_m
  have hfq_bd : ∀ q z, |fq q z| ≤ B := abs_dwCellRestrict_le Rm hB hfM_bd
  have hfq_tbd : ∀ q y, y ∈ unitSquare → |cL * torusEmbed N (fq q) y| ≤ cL * B := fun q y _ => by
    rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le N (hfq_bd q) y) hcL
  let Xq : Q → GFFSample → ℝ := fun q =>
    phiSmeared (torusMass N dwRescaleMass) hNm0 ((measurable_torusEmbed N (hfq_m q)).const_mul cL) (mul_nonneg hcL hB) (hfq_tbd q)
  have hsum_ae : phiSmeared (torusMass N dwRescaleMass) hNm0 ((measurable_torusEmbed N hfM_m).const_mul cL) (mul_nonneg hcL hB)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le N hfM_bd y) hcL) =ᵐ[μ]
      fun ω => ∑ q : Q, Xq q ω := by
    rw [hμ_eq]; refine ae_dw_of_ae_gff hNm0 hlamN ?_
    have hLp : wickSmearedLimit (torusMass N dwRescaleMass) hNm0 le_rfl ((measurable_torusEmbed N hfM_m).const_mul cL) (mul_nonneg hcL hB)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le N hfM_bd y) hcL) =
      ∑ q : Q, wickSmearedLimit (torusMass N dwRescaleMass) hNm0 le_rfl ((measurable_torusEmbed N (hfq_m q)).const_mul cL)
        (mul_nonneg hcL hB) (hfq_tbd q) := by
      refine tendsto_nhds_unique (tendsto_wickSmearedLp _ hNm0 le_rfl _ _ _)
        ((tendsto_finsetSum Finset.univ fun q _ => tendsto_wickSmearedLp _ hNm0 le_rfl _ _ _).congr fun K => Lp.ext ?_)
      filter_upwards [MemLp.coeFn_toLp (memLp_wickSmeared _ hNm0 K 1 ((measurable_torusEmbed N hfM_m).const_mul cL) (mul_nonneg hcL hB)
          (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le N hfM_bd y) hcL) 2 (by simp)),
        lp_coeFn_finset_sum Finset.univ (fun q : Q => wickSmearedLp _ hNm0 K 1 ((measurable_torusEmbed N (hfq_m q)).const_mul cL) (mul_nonneg hcL hB) (hfq_tbd q)),
        ae_all_iff.mpr fun q : Q => MemLp.coeFn_toLp (memLp_wickSmeared _ hNm0 K 1 ((measurable_torusEmbed N (hfq_m q)).const_mul cL) (mul_nonneg hcL hB) (hfq_tbd q) 2 (by simp))] with ω h1 h2 h3
      dsimp only [wickSmearedLp] at h1 h2 h3 ⊢; rw [h1, h2]; simp_rw [h3]; unfold wickSmeared
      have hcont : Continuous fun x : ℝ × ℝ => wickPoly 1 (gffVar (torusMass N dwRescaleMass) K) (gffCutoff K ω x) :=
        (continuous_wickPoly 1 _).comp (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_fourierBasis2D _))
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hcont.continuousOn
      rw [← integral_finsetSum Finset.univ
        (f := fun q x => wickPoly 1 (gffVar (torusMass N dwRescaleMass) K) (gffCutoff K ω x) * (cL * torusEmbed N (fq q) x))
        fun q _ => (integrableOn_const (C := max C 0 * (cL * B)) (hs := by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          (hcont.measurable.mul ((measurable_torusEmbed N (hfq_m q)).const_mul cL)).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hC y hy : |_| ≤ C).trans (le_max_left _ _))
              (hfq_tbd q y hy) (abs_nonneg _) (le_max_right _ _))]
      exact setIntegral_congr_fun measurableSet_unitSquare fun y _ => by
        dsimp only; unfold torusEmbed; rw [sum_dwCellRestrict Rm hfM_supp, Finset.mul_sum, Finset.mul_sum]
    filter_upwards [phiSmeared_ae_eq _ hNm0 ((measurable_torusEmbed N hfM_m).const_mul cL) _ _,
      lp_coeFn_finset_sum Finset.univ (fun q : Q => wickSmearedLimit _ hNm0 le_rfl ((measurable_torusEmbed N (hfq_m q)).const_mul cL) (mul_nonneg hcL hB) (hfq_tbd q)),
      ae_all_iff.mpr fun q : Q => phiSmeared_ae_eq _ hNm0 ((measurable_torusEmbed N (hfq_m q)).const_mul cL) (mul_nonneg hcL hB) (hfq_tbd q)] with ω h1 h2 h3
    rw [h1, hLp, h2]; exact Finset.sum_congr rfl fun q _ => (h3 q).symm
  have hcell_bd : ∀ q : Q, ∫⁻ ω, ENNReal.ofReal (Real.exp ((Fintype.card Q : ℝ) * Xq q ω)) ∂μ ≤
      ENNReal.ofReal (dwExpBoundConst m lam σ R B) := fun q => by
    let sh : ℝ × ℝ := (((q.1.1 : ℤ) - (Rm : ℤ) : ℝ) / (N : ℝ), ((q.2.1 : ℤ) - (Rm : ℤ) : ℝ) / (N : ℝ))
    let shift : ℝ × ℝ → ℝ × ℝ := fun y => fractPt (y.1 + sh.1, y.2 + sh.2)
    have hshift_m : Measurable shift := measurable_fractPt.comp ((measurable_fst.add measurable_const).prodMk (measurable_snd.add measurable_const))
    let hq : ℝ × ℝ → ℝ := fun y => if y.1 < 1 ∧ y.2 < 1 then ((2 * R) ^ 2 : ℝ) * torusEmbed N (fq q) (shift y) else 0
    have hhq_m : Measurable hq := Measurable.ite ((measurableSet_Iio.preimage measurable_fst).inter (measurableSet_Iio.preimage measurable_snd))
      (((measurable_torusEmbed N (hfq_m q)).comp hshift_m).const_mul _) measurable_const
    have hB' : 0 ≤ ((2 * R) ^ 2 : ℝ) * B := mul_nonneg (sq_nonneg _) hB
    have hhq_bd : ∀ y ∈ unitSquare, |hq y| ≤ ((2 * R) ^ 2 : ℝ) * B := fun y _ => by
      dsimp only [hq]; split_ifs
      · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le N (hfq_bd q) _) (sq_nonneg _)
      · simpa using hB'
    have hsupp := torusEmbed_dwCellRestrict_shift N Rm hN_ge q fM
    have hhq_s1 : ∀ y ∈ unitSquare, ((2 ^ (r + k) : ℕ) : ℝ)⁻¹ < y.1 → hq y = 0 := fun y hy hy1 => by
      dsimp only [hq, fq, shift]; split_ifs with hlt
      · rw [hsupp.1 y hy hlt.1 hy1, mul_zero]
      · rfl
    have hhq_s2 : ∀ y ∈ unitSquare, ((2 ^ (r + k) : ℕ) : ℝ)⁻¹ < y.2 → hq y = 0 := fun y hy hy2 => by
      dsimp only [hq, fq, shift]; split_ifs with hlt
      · rw [hsupp.2 y hy hlt.2 hy2, mul_zero]
      · rfl
    have hcb := dw_chessboard_exp_phi_unitCell (r + k) hm hlam hσ2 ha_lo ha_hi hb_lo hb_hi hZ' hhq_m hB' hhq_bd hhq_s1 hhq_s2
    rw [hμ_eq]
    rw [← (measurePreserving_gffTranslate_dw _ hNm0 hlamN _ _ (-sh.1, -sh.2)).lintegral_comp_emb
      (gffTranslateEquiv (-sh.1, -sh.2)).measurableEmbedding]
    refine (le_of_eq (lintegral_congr_ae (ae_dw_of_ae_gff hNm0 hlamN ?_))).trans hcb
    have htr := wickSmearedLimit_comp_mp hNm0 le_rfl (gffTranslateEquiv (-sh.1, -sh.2))
      (measurePreserving_gffTranslate _ hNm0 (-sh.1, -sh.2))
      ((measurable_torusEmbed N (hfq_m q)).const_mul cL)
      (((measurable_torusEmbed N (hfq_m q)).comp hshift_m).const_mul cL)
      (mul_nonneg hcL hB) (mul_nonneg hcL hB) (hfq_tbd q)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le N (hfq_bd q) _) hcL)
      (fun K ω => by
        change wickSmeared _ K 1 _ (gffTranslate (-sh.1, -sh.2) ω) = _
        rw [wickSmeared_translate _ K 1 (-sh.1, -sh.2) ((measurable_torusEmbed N (hfq_m q)).const_mul cL) (mul_nonneg hcL hB) (hfq_tbd q) ω]
        unfold wickSmeared; exact setIntegral_congr_fun measurableSet_unitSquare fun y _ => by
          dsimp only [shift, Function.comp_apply]; simp only [sub_neg_eq_add])
    have hcm := wickSmearedLimit_const_mul hNm0 le_rfl (Fintype.card Q : ℝ)
      (((measurable_torusEmbed N (hfq_m q)).comp hshift_m).const_mul cL) (mul_nonneg hcL hB)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le N (hfq_bd q) _) hcL)
    have hae_test : (fun y => (Fintype.card Q : ℝ) * (cL * torusEmbed N (fq q) (shift y))) =ᵐ[volume.restrict unitSquare]
        fun y => ((2 ^ (r + k) : ℕ) : ℝ) ^ 2 * hq y :=
      openUnitSquare_ae_mem_dw.mono fun y hy => by
        dsimp only [hq, cL]; rw [if_pos hy, hcardR]; dsimp only [Rm]
        have hN_cast : ((2 ^ (r + k) : ℕ) : ℝ) = (M : ℝ) * ((2 ^ k : ℕ) : ℝ) := by dsimp [M]; rw [pow_add]; push_cast; rfl
        rw [hN_cast]; push_cast; ring
    have heq_lp := wickSmearedLimit_ae_eq_of_ae_test hNm0 le_rfl
      ((((measurable_torusEmbed N (hfq_m q)).comp hshift_m).const_mul cL).const_mul (Fintype.card Q : ℝ))
      (hhq_m.const_mul _)
      (mul_nonneg (abs_nonneg (Fintype.card Q : ℝ)) (mul_nonneg hcL hB)) (mul_nonneg (sq_nonneg (((2 ^ (r + k) : ℕ) : ℝ))) hB')
      (fun y _ => by rw [abs_mul, abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_torusEmbed_le N (hfq_bd q) _) hcL) (abs_nonneg (Fintype.card Q : ℝ)))
      (fun y hy => by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (hhq_bd y hy) (sq_nonneg _))
      hae_test
    filter_upwards [(measurePreserving_gffTranslate _ hNm0 (-sh.1, -sh.2)).quasiMeasurePreserving.ae
        (phiSmeared_ae_eq _ hNm0 ((measurable_torusEmbed N (hfq_m q)).const_mul cL) (mul_nonneg hcL hB) (hfq_tbd q)),
      htr, Lp.coeFn_smul (Fintype.card Q : ℝ) (wickSmearedLimit _ hNm0 le_rfl
        (((measurable_torusEmbed N (hfq_m q)).comp hshift_m).const_mul cL) (mul_nonneg hcL hB)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le N (hfq_bd q) _) hcL)),
      phiSmeared_ae_eq _ hNm0 (hhq_m.const_mul _) (mul_nonneg (sq_nonneg (((2 ^ (r + k) : ℕ) : ℝ))) hB')
        (fun y hy => by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (hhq_bd y hy) (sq_nonneg _))] with ω a1 a2 a3 a4
    dsimp only [Function.comp_apply, Xq]
    have a1' : phiSmeared _ hNm0 ((measurable_torusEmbed N (hfq_m q)).const_mul cL) (mul_nonneg hcL hB) (hfq_tbd q) (gffTranslate (-sh.1, -sh.2) ω) =
        (wickSmearedLimit _ hNm0 le_rfl ((measurable_torusEmbed N (hfq_m q)).const_mul cL) (mul_nonneg hcL hB) (hfq_tbd q) : GFFSample → ℝ) (gffTranslate (-sh.1, -sh.2) ω) := a1
    have a2' : (wickSmearedLimit _ hNm0 le_rfl ((measurable_torusEmbed N (hfq_m q)).const_mul cL) (mul_nonneg hcL hB) (hfq_tbd q) : GFFSample → ℝ) (gffTranslate (-sh.1, -sh.2) ω) = _ := a2
    congr 2; rw [a1', a2', ← smul_eq_mul, ← Pi.smul_apply, ← a3, ← hcm, heq_lp, ← a4]
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (phiTorus k hm hf_meas hB hf_bd ω)) ∂μ ≤
      ENNReal.ofReal (dwExpBoundConst m lam σ R B) := by
    rw [lintegral_congr_ae ((hphi_mass.trans hsum_ae).mono fun ω hω => congrArg (fun t => ENNReal.ofReal (Real.exp t)) hω)]
    refine (lintegral_exp_sum_le_avg_dw fun q => measurable_phiSmeared _ _ _ _ _).trans ?_
    refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun q _ => hcell_bd q)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]
  have hi : Integrable (fun ω => Real.exp (phiTorus k hm hf_meas hB hf_bd ω)) μ := by
    refine ⟨(Real.continuous_exp.measurable.comp (measurable_phiTorus k hm hf_meas hB hf_bd)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_congr fun _ => Real.enorm_eq_ofReal (Real.exp_pos _).le]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (dwExpBoundConst_pos m lam σ R B).le).mp hlint

end

end SymmetryPhysics.QFT2D.Phi42D
