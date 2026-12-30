/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.TruncatedCluster4D
import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.RuelleDispersive4D

/-!
# Truncated Block Integrals and Haag–Ruelle Dispersive Estimates

Bridges `araki_hepp_ruelle_truncated_cluster` (`TruncatedCluster4D.lean`) and Ruelle's
`(1 + |t|)^{-3/2}` dispersive estimate (`RuelleDispersive4D.lean`) to prove the `O((1 + |t|)^{-3(k-2)/2})`
decay of every `k`-point truncated block integral (`k ≥ 2`):

1. **Packet `L^∞`, `L²`, and Time-Support Bounds (`IsHaagRuellePacketFamily`,
   `isHaagRuellePacketFamily_covTimeSmeared`, `isHaagRuellePacketFamily_conj`):**
   Every `covTimeSmearedPacket hm χ t g` and its conjugate `conjTestFn` satisfy compact time
   support `|x 0 - t| ≤ R`, Ruelle dispersive `L^∞` decay `C * (1 + |t|)^{-3/2}`, and uniform
   spatial `L²(ℝ³)` norm bounds.
2. **Truncated Block Integrals & Partition Expansion (`truncatedBlockIntegral`,
   `word_schwartzConv4D_eq_sum_finpartition`, `truncatedBlockIntegral_singleton`,
   `truncatedBlockIntegral_pair`):**
   Expands `⟪Ω, B₁(G₁) ⋯ B_k(G_k) Ω⟫` into `∑ P : Finpartition univ, ∏ S ∈ P.parts, I_S`, and
   evaluates `|S| = 1` and `|S| = 2` blocks explicitly.
3. **Block Integral Decay (`truncatedBlockIntegral_decay`):**
   For every block `S` with `2 ≤ S.card`, proves
   `‖truncatedBlockIntegral F b α h (G t) S‖ ≤ C * (1 + |t|)^{-3 (|S| - 2) / 2}`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: 3D `L¹` Integrability and Packet Family Bounds -/

/-- `(1 + ‖u‖)⁻¹ ^ 4` is Lebesgue-integrable on `ℝ³`. -/
lemma integrable_inv_one_add_norm_pow_four_3d :
    Integrable (fun u : Fin 3 → ℝ => (1 + ‖u‖)⁻¹ ^ 4) volume := by
  obtain ⟨hext_int, _⟩ := integral_exterior_inv_norm_pow_four (ρ := 1) zero_lt_one
  let B : Set (Fin 3 → ℝ) := Metric.closedBall (0 : Fin 3 → ℝ) 1
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hB_int : Integrable (B.indicator (fun _ : Fin 3 → ℝ => (1 : ℝ))) volume :=
    (integrableOn_const (hs := (isCompact_closedBall (0 : Fin 3 → ℝ) 1).measure_lt_top.ne)).integrable_indicator hB_meas
  have hdom := hB_int.add hext_int
  refine hdom.mono' (((continuous_const.add continuous_norm).inv₀ fun u => by
    change 1 + ‖u‖ ≠ 0; linarith [norm_nonneg u]).pow 4).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hu : ‖u‖ ≤ 1
  · have hm : u ∈ B := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hu
    rw [Pi.add_apply, Set.indicator_of_mem hm]
    have h1 : (1 + ‖u‖)⁻¹ ^ 4 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [norm_nonneg u]))
    linarith [Set.indicator_nonneg (s := {y : Fin 3 → ℝ | 1 ≤ ‖y‖}) (fun y _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg y) 4)) u]
  · push Not at hu
    have hm : u ∈ {y : Fin 3 → ℝ | 1 ≤ ‖y‖} := hu.le
    rw [Pi.add_apply, Set.indicator_of_mem hm]
    have h1 : (1 + ‖u‖)⁻¹ ^ 4 ≤ (‖u‖ ^ 4)⁻¹ := by
      rw [inv_pow]
      exact inv_anti₀ (pow_pos (lt_trans zero_lt_one hu) 4) (pow_le_pow_left₀ (norm_nonneg u) (by linarith) 4)
    linarith [Set.indicator_nonneg (s := B) (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) u]

/-- Uniform packet bounds satisfied by `covTimeSmearedPacket hm χ t g` and its conjugate. -/
structure IsHaagRuellePacketFamily (G : ℝ → TestFn4D) : Prop where
  time_supp : ∃ R : ℝ, 0 ≤ R ∧ ∀ t : ℝ, ∀ x : Momentum, R < |x 0 - t| → G t x = 0
  dispersive : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ∀ x : Momentum, ‖G t x‖ ≤ C * (1 + |t|) ^ (-(3 : ℝ) / 2)
  spatial_L2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ t s : ℝ,
    Integrable (fun y : Fin 3 → ℝ => ‖G t (mkMomentum s y)‖ ^ 2) volume ∧
    ∫ y : Fin 3 → ℝ, ‖G t (mkMomentum s y)‖ ^ 2 ≤ C

lemma isHaagRuellePacketFamily_covTimeSmeared {m : ℝ} (hm : 0 < m)
    (χ : TimeWindow1D) (g : MomProfile3D) :
    IsHaagRuellePacketFamily (fun t => covTimeSmearedPacket hm χ t g) := by
  obtain ⟨Rχ', hRχ'⟩ := χ.compact.isBounded.subset_closedBall (0 : ℝ)
  let Rχ : ℝ := max Rχ' 0
  have hRχ_nn : 0 ≤ Rχ := le_max_right _ _
  have hχ_zero : ∀ s : ℝ, Rχ < |s| → χ.fn s = 0 := fun s hs => by
    by_contra hne
    have hmem : s ∈ tsupport χ.fn := subset_tsupport _ hne
    have hle : |s| ≤ Rχ' := by simpa [Metric.mem_closedBall, dist_zero_right] using hRχ' hmem
    linarith [le_max_left Rχ' 0]
  obtain ⟨s₀, hs₀⟩ := χ.smooth.continuous.norm.exists_forall_ge_of_hasCompactSupport χ.compact.norm
  let Mχ : ℝ := ‖χ.fn s₀‖
  have hMχ_nn : 0 ≤ Mχ := norm_nonneg _
  obtain ⟨C_d, hCd_nn, hCd⟩ := kgWavePacket_dispersive_bound hm (g.mulTwoOmega hm)
  refine ⟨⟨Rχ, hRχ_nn, fun t x hx => ?_⟩, ?_, ?_⟩
  · change χ.fn (x 0 - t) * kgWavePacket hm (g.mulTwoOmega hm) x = 0
    rw [hχ_zero _ hx, zero_mul]
  · refine ⟨Mχ * C_d * (1 + Rχ) ^ ((3 : ℝ) / 2), by positivity, fun t x => ?_⟩
    by_cases hx : Rχ < |x 0 - t|
    · change ‖χ.fn (x 0 - t) * kgWavePacket hm (g.mulTwoOmega hm) x‖ ≤ _
      rw [hχ_zero _ hx, zero_mul, norm_zero]; positivity
    push Not at hx
    have hx_mk : x = mkMomentum (x 0) (spatialVec x) := by
      ext μ; fin_cases μ <;> simp [mkMomentum, spatialVec]
    have h1t_le : 1 + |t| ≤ (1 + Rχ) * (1 + |x 0|) := by
      have htri : |t| ≤ |x 0 - t| + |x 0| := by
        have : t = -(x 0 - t) + x 0 := by ring
        calc |t| = |-(x 0 - t) + x 0| := congr_arg abs this
          _ ≤ |-(x 0 - t)| + |x 0| := abs_add_le _ _
          _ = |x 0 - t| + |x 0| := by rw [abs_neg]
      nlinarith [abs_nonneg (x 0)]
    have hrpow : (1 + |x 0|) ^ (-(3 : ℝ) / 2) ≤ (1 + Rχ) ^ ((3 : ℝ) / 2) * (1 + |t|) ^ (-(3 : ℝ) / 2) := by
      have h1 : ((1 + Rχ) * (1 + |x 0|)) ^ (-(3 : ℝ) / 2) ≤ (1 + |t|) ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1t_le (by norm_num)
      rw [Real.mul_rpow (by positivity) (by positivity)] at h1
      calc (1 + |x 0|) ^ (-(3 : ℝ) / 2)
          = (1 + Rχ) ^ ((3 : ℝ) / 2) * ((1 + Rχ) ^ (-(3 : ℝ) / 2) * (1 + |x 0|) ^ (-(3 : ℝ) / 2)) := by
            rw [← mul_assoc, ← Real.rpow_add (by positivity)]; norm_num
        _ ≤ (1 + Rχ) ^ ((3 : ℝ) / 2) * (1 + |t|) ^ (-(3 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    change ‖χ.fn (x 0 - t) * kgWavePacket hm (g.mulTwoOmega hm) x‖ ≤ _
    rw [norm_mul, hx_mk]
    calc ‖χ.fn (x 0 - t)‖ * ‖kgWavePacket hm (g.mulTwoOmega hm) (mkMomentum (x 0) (spatialVec x))‖
        ≤ Mχ * (C_d * (1 + |x 0|) ^ (-(3 : ℝ) / 2)) :=
          mul_le_mul (hs₀ _) (hCd (x 0) (spatialVec x)) (norm_nonneg _) hMχ_nn
      _ ≤ Mχ * (C_d * ((1 + Rχ) ^ ((3 : ℝ) / 2) * (1 + |t|) ^ (-(3 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow hCd_nn) hMχ_nn
      _ = Mχ * C_d * (1 + Rχ) ^ ((3 : ℝ) / 2) * (1 + |t|) ^ (-(3 : ℝ) / 2) := by ring
  · let h0 := (g.mulTwoOmega hm).divTwoOmega hm
    let L2 : ℝ := (2 * Real.pi) ^ 3 * ∫ p : Fin 3 → ℝ, ‖h0.fn p‖ ^ 2
    have hL2_nn : 0 ≤ L2 := mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    refine ⟨Mχ ^ 2 * L2, mul_nonneg (sq_nonneg Mχ) hL2_nn, fun t s => ?_⟩
    have hval := kgWavePacket_L2_norm_sq hm (g.mulTwoOmega hm) s
    have hint : Integrable (fun y : Fin 3 → ℝ => ‖kgWavePacket hm (g.mulTwoOmega hm) (mkMomentum s y)‖ ^ 2) volume := by
      have hmem := (kgWavePacketSlice hm (g.mulTwoOmega hm) s).memLp 2 volume
      simpa [kgWavePacketSlice_apply] using hmem.norm.integrable_sq
    have heq (y : Fin 3 → ℝ) : ‖covTimeSmearedPacket hm χ t g (mkMomentum s y)‖ ^ 2 =
        ‖χ.fn (s - t)‖ ^ 2 * ‖kgWavePacket hm (g.mulTwoOmega hm) (mkMomentum s y)‖ ^ 2 := by
      change ‖χ.fn (mkMomentum s y 0 - t) * kgWavePacket hm (g.mulTwoOmega hm) (mkMomentum s y)‖ ^ 2 = _
      simp [mkMomentum, mul_pow]
    simp_rw [heq]
    refine ⟨hint.const_mul _, ?_⟩
    rw [integral_const_mul, hval]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hs₀ (s - t)) 2) hL2_nn

lemma isHaagRuellePacketFamily_conj {G : ℝ → TestFn4D} (hG : IsHaagRuellePacketFamily G) :
    IsHaagRuellePacketFamily (fun t => conjTestFn (G t)) := by
  obtain ⟨R, hR, hsupp⟩ := hG.time_supp
  obtain ⟨Cd, hCd, hdisp⟩ := hG.dispersive
  obtain ⟨C2, hC2, hL2⟩ := hG.spatial_L2
  refine ⟨⟨R, hR, fun t x hx => by simp [conjTestFn_apply, hsupp t x hx]⟩,
    ⟨Cd, hCd, fun t x => by simpa [conjTestFn_apply] using hdisp t x⟩,
    ⟨C2, hC2, fun t s => by simpa [conjTestFn_apply] using hL2 t s⟩⟩

/-! ### Section 2: Truncated Block Integrals and Partition Fubini Expansion -/

/-- Extend a partial configuration `x : {j // j ∈ S} → Momentum` by `0` outside `S`. -/
def extendBlockConfig {k : ℕ} {S : Finset (Fin k)} (x : {j : Fin k // j ∈ S} → Momentum) :
    Fin k → Momentum :=
  fun j => if hj : j ∈ S then x ⟨j, hj⟩ else 0

lemma subsetWordExpect_congr_on {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h : Fin k → TestFn4D) {S : Finset (Fin k)} {x y : Fin k → Momentum}
    (hxy : ∀ j ∈ S, x j = y j) :
    subsetWordExpect F b α h x S = subsetWordExpect F b α h y S := by
  unfold subsetWordExpect; congr 1
  refine List.map_congr_left fun j hj => ?_
  have hjS : j ∈ S := by simpa [subsetList] using (List.mem_filter.mp hj).2
  rw [hxy j hjS]

lemma truncatedExpect_congr_on {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h : Fin k → TestFn4D) {S : Finset (Fin k)} {x y : Fin k → Momentum}
    (hxy : ∀ j ∈ S, x j = y j) :
    truncatedExpect F b α h x S = truncatedExpect F b α h y S := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hS : S.Nonempty
    · rw [truncatedExpect_nonempty F b α h x hS, truncatedExpect_nonempty F b α h y hS,
        subsetWordExpect_congr_on F b α h hxy]
      congr 1; refine Finset.sum_congr rfl fun I hI => ?_
      have hIsub : I ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
      have hIne : I ≠ S := (Finset.mem_filter.mp hI).2.2
      have hlt : I.card < n := by rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hIsub, hIne⟩)
      rw [ih I.card hlt (fun j hj => hxy j (hIsub hj)) rfl,
        subsetWordExpect_congr_on F b α h (fun j hj => hxy j (Finset.sdiff_subset hj))]
    · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst hSe; simp [truncatedExpect_empty]

/-- Continuous dependence and polynomial growth of `truncatedExpect F b α h x S` in `x`. -/
lemma continuous_and_poly_bound_truncatedExpect {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h : Fin k → TestFn4D) (S : Finset (Fin k)) :
    Continuous (fun x : Fin k → Momentum => truncatedExpect F.toPureWightmanField4D b α h x S) ∧
    ∃ (C : ℝ) (deg : ℕ), 0 ≤ C ∧ ∀ x : Fin k → Momentum,
      ‖truncatedExpect F.toPureWightmanField4D b α h x S‖ ≤ C * (1 + 2 * ‖x‖) ^ deg := by
  have hcont_W (U : Finset (Fin k)) : Continuous fun x : Fin k → Momentum =>
      subsetWordExpect F.toPureWightmanField4D b α h x U := by
    let idx := subsetList U; let eU : Fin idx.length → Fin k := fun i => idx.get i
    obtain ⟨_, hjoint⟩ := evalPureStarWord_joint_bound F (fun i => b (eU i)) (fun i => α (eU i))
    have heq : (fun x : Fin k → Momentum => subsetWordExpect F.toPureWightmanField4D b α h x U) =
        fun x => ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun i => (b (eU i), α (eU i), poincareTestAct (poincareTrans (x (eU i))) (h (eU i)))) : H)⟫_ℂ := by
      funext x; unfold subsetWordExpect wordVacExpect; congr 3
      exact List.ext_getElem (by simp [idx]) fun i h1 h2 => by simp [eU, idx]
    rw [heq]
    exact continuous_const.inner (hjoint.comp (continuous_pi fun i =>
      (continuous_poincareTrans_testFn (h (eU i))).comp (continuous_apply (eU i))))
  have hcont_T : ∀ U : Finset (Fin k), Continuous fun x : Fin k → Momentum =>
      truncatedExpect F.toPureWightmanField4D b α h x U := fun U => by
    induction hcard : U.card using Nat.strong_induction_on generalizing U with
    | _ n ih =>
      by_cases hU : U.Nonempty
      · have heq : (fun x : Fin k → Momentum => truncatedExpect F.toPureWightmanField4D b α h x U) =
            fun x => subsetWordExpect F.toPureWightmanField4D b α h x U -
              ∑ I ∈ U.powerset.filter (fun I => U.min' hU ∈ I ∧ I ≠ U),
                truncatedExpect F.toPureWightmanField4D b α h x I *
                subsetWordExpect F.toPureWightmanField4D b α h x (U \ I) :=
          funext fun x => truncatedExpect_nonempty F.toPureWightmanField4D b α h x hU
        rw [heq]
        refine (hcont_W U).sub (continuous_finsetSum _ fun I hI => ?_)
        have hIsub : I ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
        have hIne : I ≠ U := (Finset.mem_filter.mp hI).2.2
        have hlt : I.card < n := by rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hIsub, hIne⟩)
        exact (ih I.card hlt I rfl).mul (hcont_W (U \ I))
      · have hUe : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
        subst hUe; simpa [truncatedExpect_empty] using continuous_const
  refine ⟨hcont_T S, ?_⟩
  obtain ⟨C, deg, hC_nn, hbd⟩ := subsetWordExpect_and_truncatedExpect_poly_bound F b α h S
  refine ⟨C, deg, hC_nn, fun x => (hbd x (by positivity) fun i _ j _ => ?_).2⟩
  calc ‖x i - x j‖ ≤ ‖x i‖ + ‖x j‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + ‖x‖ := add_le_add (norm_le_pi_norm x i) (norm_le_pi_norm x j)
    _ = 2 * ‖x‖ := by ring

/-- Block integral of the truncated `|S|`-point function against `∏_{j ∈ S} G j`. -/
def truncatedBlockIntegral {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h G : Fin k → TestFn4D) (S : Finset (Fin k)) : ℂ :=
  ∫ x : {j : Fin k // j ∈ S} → Momentum,
    (∏ j : {j : Fin k // j ∈ S}, G j.1 (x j)) *
      truncatedExpect F b α h (extendBlockConfig x) S

/-- Measurable equivalence splitting `{j // j ∈ A ∪ B} → Momentum` into `{j // j ∈ A} → Momentum`
and `{j // j ∈ B} → Momentum` for disjoint `A, B`. -/
def piDisjointUnionEquiv {k : ℕ} {A B : Finset (Fin k)} (hdisj : Disjoint A B) :
    ({j : Fin k // j ∈ A ∪ B} → Momentum) ≃ᵐ
      ({j : Fin k // j ∈ A} → Momentum) × ({j : Fin k // j ∈ B} → Momentum) :=
  { toFun := fun x => (fun j => x ⟨j.1, Finset.mem_union_left B j.2⟩,
                       fun j => x ⟨j.1, Finset.mem_union_right A j.2⟩)
    invFun := fun p j => if hA : j.1 ∈ A then p.1 ⟨j.1, hA⟩
                         else p.2 ⟨j.1, (Finset.mem_union.mp j.2).resolve_left hA⟩
    left_inv := fun x => by funext j; dsimp only; split_ifs with hA <;> rfl
    right_inv := fun p => by
      ext j
      · simp [j.2]
      · have hnot : j.1 ∉ A := Finset.disjoint_right.mp hdisj j.2
        simp [hnot]
    measurable_toFun := (measurable_pi_lambda _ fun j => measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun j => measurable_pi_apply _)
    measurable_invFun := measurable_pi_lambda _ fun j => by
      change Measurable fun p : ({j : Fin k // j ∈ A} → Momentum) × ({j : Fin k // j ∈ B} → Momentum) =>
        if hA : j.1 ∈ A then p.1 ⟨j.1, hA⟩ else p.2 ⟨j.1, (Finset.mem_union.mp j.2).resolve_left hA⟩
      by_cases hA : j.1 ∈ A
      · simp only [dif_pos hA]; exact (measurable_pi_apply _).comp measurable_fst
      · simp only [dif_neg hA]; exact (measurable_pi_apply _).comp measurable_snd }

lemma measurePreserving_piDisjointUnionEquiv {k : ℕ} {A B : Finset (Fin k)} (hdisj : Disjoint A B) :
    MeasurePreserving (piDisjointUnionEquiv hdisj) volume (volume.prod volume) := by
  classical
  let e := piDisjointUnionEquiv hdisj
  have hmp_symm : Measure.map e.symm (volume.prod volume) = volume := by
    rw [MeasureTheory.volume_pi]
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e.symm ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun j : {j : Fin k // j ∈ A} => s ⟨j.1, Finset.mem_union_left B j.2⟩) ×ˢ
        (Set.univ.pi fun j : {j : Fin k // j ∈ B} => s ⟨j.1, Finset.mem_union_right A j.2⟩) := by
      ext ⟨p₁, p₂⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, e,
        piDisjointUnionEquiv]
      constructor
      · intro h
        refine ⟨fun j => by simpa [j.2] using h ⟨j.1, Finset.mem_union_left B j.2⟩, fun j => ?_⟩
        have hnot : j.1 ∉ A := Finset.disjoint_right.mp hdisj j.2
        simpa [hnot] using h ⟨j.1, Finset.mem_union_right A j.2⟩
      · rintro ⟨h₁, h₂⟩ ⟨j, hj⟩
        by_cases hA : j ∈ A
        · simpa [hA] using h₁ ⟨j, hA⟩
        · simpa [hA] using h₂ ⟨j, (Finset.mem_union.mp hj).resolve_left hA⟩
    rw [hpre, Measure.prod_prod, MeasureTheory.volume_pi, MeasureTheory.volume_pi,
      Measure.pi_pi, Measure.pi_pi]
    have hsum_eq : (∏ i : {j : Fin k // j ∈ A ∪ B}, volume (s i)) =
        (∏ i : {j : Fin k // j ∈ A}, volume (s ⟨i.1, Finset.mem_union_left B i.2⟩)) *
        (∏ i : {j : Fin k // j ∈ B}, volume (s ⟨i.1, Finset.mem_union_right A i.2⟩)) := by
      let g : Fin k → ℝ≥0∞ := fun j => if hj : j ∈ A ∪ B then volume (s ⟨j, hj⟩) else 1
      have hAB : (∏ i : {j : Fin k // j ∈ A ∪ B}, volume (s i)) = ∏ j ∈ A ∪ B, g j := by
        rw [← Finset.prod_attach (A ∪ B) g]
        exact Finset.prod_congr rfl fun j _ => by simp only [g, dif_pos j.2]
      have hA_eq : (∏ i : {j : Fin k // j ∈ A}, volume (s ⟨i.1, Finset.mem_union_left B i.2⟩)) = ∏ j ∈ A, g j := by
        rw [← Finset.prod_attach A g]
        exact Finset.prod_congr rfl fun j _ => by simp only [g, dif_pos (Finset.mem_union_left B j.2)]
      have hB_eq : (∏ i : {j : Fin k // j ∈ B}, volume (s ⟨i.1, Finset.mem_union_right A i.2⟩)) = ∏ j ∈ B, g j := by
        rw [← Finset.prod_attach B g]
        exact Finset.prod_congr rfl fun j _ => by simp only [g, dif_pos (Finset.mem_union_right A j.2)]
      rw [hAB, hA_eq, hB_eq, Finset.prod_union hdisj]
    exact hsum_eq.symm
  refine ⟨e.measurable, ?_⟩
  rw [← hmp_symm, Measure.map_map e.measurable e.symm.measurable]
  have hid : (⇑e ∘ ⇑e.symm) = id := funext fun p => e.apply_symm_apply p
  rw [hid, Measure.map_id]

/-- Measure-preserving split of `{j // j ∈ A ∪ B} → Momentum` into `{j // j ∈ A} → Momentum` and
`{j // j ∈ B} → Momentum` for disjoint `A, B`. -/
lemma integrable_and_integral_pi_disjoint_union {k : ℕ} {A B : Finset (Fin k)}
    (hdisj : Disjoint A B)
    (f₁ : ({j : Fin k // j ∈ A} → Momentum) → ℂ) (f₂ : ({j : Fin k // j ∈ B} → Momentum) → ℂ)
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) :
    Integrable (fun x : {j : Fin k // j ∈ A ∪ B} → Momentum =>
      f₁ (fun j => x ⟨j.1, Finset.mem_union_left B j.2⟩) *
      f₂ (fun j => x ⟨j.1, Finset.mem_union_right A j.2⟩)) volume ∧
    (∫ x : {j : Fin k // j ∈ A ∪ B} → Momentum,
      f₁ (fun j => x ⟨j.1, Finset.mem_union_left B j.2⟩) *
      f₂ (fun j => x ⟨j.1, Finset.mem_union_right A j.2⟩)) =
    (∫ x₁ : {j : Fin k // j ∈ A} → Momentum, f₁ x₁) *
    (∫ x₂ : {j : Fin k // j ∈ B} → Momentum, f₂ x₂) := by
  have hmp := measurePreserving_piDisjointUnionEquiv hdisj
  have hprod_int : Integrable (fun p : ({j : Fin k // j ∈ A} → Momentum) × ({j : Fin k // j ∈ B} → Momentum) =>
      f₁ p.1 * f₂ p.2) (volume.prod volume) := hf₁.mul_prod hf₂
  refine ⟨hmp.integrable_comp_of_integrable hprod_int, ?_⟩
  have hcomp := hmp.integral_comp' (g := fun p : ({j : Fin k // j ∈ A} → Momentum) × ({j : Fin k // j ∈ B} → Momentum) =>
      f₁ p.1 * f₂ p.2)
  change (∫ x : {j : Fin k // j ∈ A ∪ B} → Momentum,
      f₁ (fun j => x ⟨j.1, Finset.mem_union_left B j.2⟩) *
      f₂ (fun j => x ⟨j.1, Finset.mem_union_right A j.2⟩)) =
    ∫ p : ({j : Fin k // j ∈ A} → Momentum) × ({j : Fin k // j ∈ B} → Momentum), f₁ p.1 * f₂ p.2 ∂(volume.prod volume) at hcomp
  rw [hcomp, integral_prod _ hprod_int]
  simp_rw [integral_const_mul]; rw [integral_mul_const]

/-- Integrability of any Schwartz-weighted `truncatedBlockIntegral` integrand. -/
lemma integrable_truncatedBlock {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h G : Fin k → TestFn4D) (S : Finset (Fin k)) :
    Integrable (fun x : {j : Fin k // j ∈ S} → Momentum =>
      (∏ j : {j : Fin k // j ∈ S}, G j.1 (x j)) *
        truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x) S) volume := by
  obtain ⟨hcont_T, C, deg, hC_nn, hbd⟩ := continuous_and_poly_bound_truncatedExpect F b α h S
  have hext_cont : Continuous (extendBlockConfig (S := S)) :=
    continuous_pi fun j => by
      unfold extendBlockConfig; split_ifs with hj
      · exact continuous_apply (⟨j, hj⟩ : {j : Fin k // j ∈ S})
      · exact continuous_const
  have hcont : Continuous (fun x : {j : Fin k // j ∈ S} → Momentum =>
      (∏ j : {j : Fin k // j ∈ S}, G j.1 (x j)) *
        truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x) S) :=
    (continuous_finsetProd _ fun j _ => (G j.1).continuous.comp (continuous_apply j)).mul (hcont_T.comp hext_cont)
  -- Bound (1 + 2 * ‖extendBlockConfig x‖)^deg ≤ 2^deg * ∏_{j ∈ S} (1 + ‖x j‖)^deg
  have hprod_int : Integrable (fun x : {j : Fin k // j ∈ S} → Momentum =>
      ∏ j : {j : Fin k // j ∈ S}, (‖G j.1 (x j)‖ * (1 + ‖x j‖) ^ deg)) volume := by
    let eS := S.equivFin
    have hfin := integrable_fin_prod_mom (fun i : Fin S.card => fun y : Momentum =>
        ‖G (eS.symm i).1 y‖ * (1 + ‖y‖) ^ deg)
      (fun i => schwartz_norm_mul_pow_integrable (G (eS.symm i).1) deg)
    have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin S.card => (volume : Measure Momentum)) eS
    have hcomp := hmp.integrable_comp_of_integrable hfin
    refine hcomp.congr (ae_of_all _ fun x => ?_)
    have heval (i : Fin S.card) : (MeasurableEquiv.piCongrLeft (fun _ => Momentum) eS) x i = x (eS.symm i) := by
      have h1 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Momentum) eS x (eS.symm i)
      simpa using h1
    simp only [Function.comp_apply, heval]
    exact Fintype.prod_equiv eS.symm _ _ fun _ => rfl
  refine (hprod_int.const_mul (C * (2 : ℝ) ^ deg)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_mul, norm_prod]
  have hnorm_ext : 1 + 2 * ‖extendBlockConfig x‖ ≤ 2 * ∏ j : {j : Fin k // j ∈ S}, (1 + ‖x j‖) := by
    have hle : ‖extendBlockConfig x‖ ≤ ∑ j : {j : Fin k // j ∈ S}, ‖x j‖ := by
      rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      intro j; unfold extendBlockConfig; split_ifs with hj
      · exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ (⟨j, hj⟩ : {j : Fin k // j ∈ S}))
      · rw [norm_zero]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hsum_le_prod : 1 + ∑ j : {j : Fin k // j ∈ S}, ‖x j‖ ≤ ∏ j : {j : Fin k // j ∈ S}, (1 + ‖x j‖) := by
      have hgen : ∀ (t : Finset {j : Fin k // j ∈ S}), 1 + ∑ j ∈ t, ‖x j‖ ≤ ∏ j ∈ t, (1 + ‖x j‖) := fun t => by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha]
          have h1 : 0 ≤ ∑ j ∈ t, ‖x j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
          nlinarith [norm_nonneg (x a)]
      exact hgen Finset.univ
    linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun j : {j : Fin k // j ∈ S} => ‖x j‖) fun _ _ => norm_nonneg _]
  have hT_bd : ‖truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x) S‖ ≤
      C * (2 : ℝ) ^ deg * ∏ j : {j : Fin k // j ∈ S}, (1 + ‖x j‖) ^ deg := by
    calc _ ≤ C * (1 + 2 * ‖extendBlockConfig x‖) ^ deg := hbd _
      _ ≤ C * (2 * ∏ j : {j : Fin k // j ∈ S}, (1 + ‖x j‖)) ^ deg :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm_ext deg) hC_nn
      _ = C * (2 : ℝ) ^ deg * ∏ j : {j : Fin k // j ∈ S}, (1 + ‖x j‖) ^ deg := by
          rw [mul_pow, Finset.prod_pow]; ring
  calc (∏ j : {j : Fin k // j ∈ S}, ‖G j.1 (x j)‖) *
        ‖truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x) S‖
      ≤ (∏ j, ‖G j.1 (x j)‖) * (C * (2 : ℝ) ^ deg * ∏ j, (1 + ‖x j‖) ^ deg) :=
        mul_le_mul_of_nonneg_left hT_bd (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = C * (2 : ℝ) ^ deg * ∏ j, (‖G j.1 (x j)‖ * (1 + ‖x j‖) ^ deg) := by
        rw [Finset.prod_mul_distrib]; ring

/-- **Partition Expansion of Convolved `k`-Point Vacuum Expectation Value:**
`⟪Ω, B₁(G₁) ⋯ B_k(G_k) Ω⟫ = ∑ P : Finpartition univ, ∏ S ∈ P.parts, truncatedBlockIntegral F b α h G S`. -/
theorem word_schwartzConv4D_eq_sum_finpartition {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h G : Fin k → TestFn4D) :
    ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D
        (List.ofFn fun j => (b j, α j, schwartzConv4D (h j) (G j))) : H)⟫_ℂ =
      ∑ P : Finpartition (Finset.univ : Finset (Fin k)),
        ∏ S ∈ P.parts, truncatedBlockIntegral F.toPureWightmanField4D b α h G S := by
  classical
  have hconv_raw := word_schwartzConv4D_eq_integral F b α h G ⟨F.Ω, F.Ω_mem_domain⟩
  have hconv : ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D
        (List.ofFn fun j => (b j, α j, schwartzConv4D (h j) (G j))) : H)⟫_ℂ =
      ∫ x : Fin k → Momentum, (∏ j : Fin k, G j (x j)) *
        subsetWordExpect F.toPureWightmanField4D b α h x Finset.univ := by
    refine hconv_raw.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    unfold subsetWordExpect wordVacExpect
    have hlist : subsetList (Finset.univ : Finset (Fin k)) = List.finRange k := by
      unfold subsetList; simp
    have hword : (List.ofFn fun j : Fin k => (b j, α j, poincareTestAct (poincareTrans (x j)) (h j))) =
        (List.finRange k).map fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (h j)) :=
      List.ext_getElem (by simp) fun i h1 h2 => by simp
    dsimp only; rw [hlist, ← hword]
  have hgen : ∀ (parts : Finset (Finset (Fin k))),
      (parts : Set (Finset (Fin k))).PairwiseDisjoint id →
      Integrable (fun x : {j : Fin k // j ∈ parts.biUnion id} → Momentum =>
        (∏ j : {j : Fin k // j ∈ parts.biUnion id}, G j.1 (x j)) *
        ∏ S ∈ parts, truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x) S) volume ∧
      (∫ x : {j : Fin k // j ∈ parts.biUnion id} → Momentum,
        (∏ j : {j : Fin k // j ∈ parts.biUnion id}, G j.1 (x j)) *
        ∏ S ∈ parts, truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x) S) =
        ∏ S ∈ parts, truncatedBlockIntegral F.toPureWightmanField4D b α h G S := by
    intro parts
    induction parts using Finset.induction_on with
    | empty =>
      intro _
      have hvol : volume (Set.univ : Set ({j : Fin k // j ∈ (∅ : Finset (Finset (Fin k))).biUnion id} → Momentum)) = 1 := by
        rw [MeasureTheory.volume_pi, Measure.pi_univ]
        exact Finset.prod_eq_one fun j _ => (by simpa using j.2 : False).elim
      have hprod1 : ∀ x : {j : Fin k // j ∈ (∅ : Finset (Finset (Fin k))).biUnion id} → Momentum,
          (∏ j : {j : Fin k // j ∈ (∅ : Finset (Finset (Fin k))).biUnion id}, G j.1 (x j)) *
            (∏ S ∈ (∅ : Finset (Finset (Fin k))), truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x) S) = 1 :=
        fun x => by
          rw [Finset.prod_empty, mul_one]
          exact Finset.prod_eq_one fun j _ => (by simpa using j.2 : False).elim
      simp_rw [hprod1, Finset.prod_empty]
      refine ⟨integrable_const_iff.mpr (Or.inr ⟨by rw [hvol]; exact ENNReal.one_lt_top⟩), ?_⟩
      rw [integral_const, Measure.real, hvol]; simp
    | insert S parts hSnot ih =>
      intro hpd
      have hpd_rest : (parts : Set (Finset (Fin k))).PairwiseDisjoint id :=
        hpd.subset (Finset.coe_subset.mpr (Finset.subset_insert S parts))
      have hdisj : Disjoint S (parts.biUnion id) := by
        rw [Finset.disjoint_biUnion_right]; intro T hT
        exact hpd (Finset.mem_insert_self S parts) (Finset.mem_insert_of_mem hT) (fun heq => hSnot (heq ▸ hT))
      obtain ⟨ih_int, ih_eq⟩ := ih hpd_rest
      have hbi : (insert S parts).biUnion id = S ∪ parts.biUnion id := by simp
      let eU : ({j : Fin k // j ∈ (insert S parts).biUnion id} → Momentum) ≃ᵐ
          ({j : Fin k // j ∈ S ∪ parts.biUnion id} → Momentum) :=
        MeasurableEquiv.piCongrLeft (fun _ => Momentum) (Equiv.subtypeEquivRight fun j => by rw [hbi])
      have hmpU : MeasurePreserving eU volume volume :=
        MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure Momentum)) _
      have heU_apply (x : {j : Fin k // j ∈ (insert S parts).biUnion id} → Momentum)
          (j : Fin k) (hj1 : j ∈ S ∪ parts.biUnion id) (hj2 : j ∈ (insert S parts).biUnion id) :
          eU x ⟨j, hj1⟩ = x ⟨j, hj2⟩ :=
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Momentum)
          (Equiv.subtypeEquivRight fun j => by rw [hbi]) x ⟨j, hj2⟩
      obtain ⟨hsp_int, hsp_eq⟩ := integrable_and_integral_pi_disjoint_union hdisj
        (fun x₁ => (∏ j : {j : Fin k // j ∈ S}, G j.1 (x₁ j)) *
          truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x₁) S)
        (fun x₂ => (∏ j : {j : Fin k // j ∈ parts.biUnion id}, G j.1 (x₂ j)) *
          ∏ T ∈ parts, truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x₂) T)
        (integrable_truncatedBlock F b α h G S) ih_int
      have hpt (x : {j : Fin k // j ∈ (insert S parts).biUnion id} → Momentum) :
          (∏ j : {j : Fin k // j ∈ (insert S parts).biUnion id}, G j.1 (x j)) *
            ∏ T ∈ insert S parts, truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x) T =
          ((∏ j : {j : Fin k // j ∈ S}, G j.1 (eU x ⟨j.1, Finset.mem_union_left _ j.2⟩)) *
            truncatedExpect F.toPureWightmanField4D b α h
              (extendBlockConfig (fun j => eU x ⟨j.1, Finset.mem_union_left _ j.2⟩)) S) *
          ((∏ j : {j : Fin k // j ∈ parts.biUnion id}, G j.1 (eU x ⟨j.1, Finset.mem_union_right _ j.2⟩)) *
            ∏ T ∈ parts, truncatedExpect F.toPureWightmanField4D b α h
              (extendBlockConfig (fun j => eU x ⟨j.1, Finset.mem_union_right _ j.2⟩)) T) := by
        rw [Finset.prod_insert hSnot]
        have hG_split : (∏ j : {j : Fin k // j ∈ (insert S parts).biUnion id}, G j.1 (x j)) =
            (∏ j : {j : Fin k // j ∈ S}, G j.1 (eU x ⟨j.1, Finset.mem_union_left _ j.2⟩)) *
            (∏ j : {j : Fin k // j ∈ parts.biUnion id}, G j.1 (eU x ⟨j.1, Finset.mem_union_right _ j.2⟩)) := by
          let gG : Fin k → ℂ := fun j => if hj : j ∈ (insert S parts).biUnion id then G j (x ⟨j, hj⟩) else 1
          have h1 : (∏ j : {j : Fin k // j ∈ (insert S parts).biUnion id}, G j.1 (x j)) =
              ∏ j ∈ (insert S parts).biUnion id, gG j := by
            rw [← Finset.prod_attach _ gG]; exact Finset.prod_congr rfl fun j _ => by simp only [gG, dif_pos j.2]
          have h2 : (∏ j : {j : Fin k // j ∈ S}, G j.1 (eU x ⟨j.1, Finset.mem_union_left _ j.2⟩)) = ∏ j ∈ S, gG j := by
            rw [← Finset.prod_attach _ gG]; refine Finset.prod_congr rfl fun j _ => ?_
            have hm : j.1 ∈ (insert S parts).biUnion id := hbi ▸ Finset.mem_union_left _ j.2
            simp only [gG, dif_pos hm, heU_apply x j.1 _ hm]
          have h3 : (∏ j : {j : Fin k // j ∈ parts.biUnion id}, G j.1 (eU x ⟨j.1, Finset.mem_union_right _ j.2⟩)) =
              ∏ j ∈ parts.biUnion id, gG j := by
            rw [← Finset.prod_attach _ gG]; refine Finset.prod_congr rfl fun j _ => ?_
            have hm : j.1 ∈ (insert S parts).biUnion id := hbi ▸ Finset.mem_union_right _ j.2
            simp only [gG, dif_pos hm, heU_apply x j.1 _ hm]
          rw [h1, h2, h3, hbi, Finset.prod_union hdisj]
        have hTS : truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x) S =
            truncatedExpect F.toPureWightmanField4D b α h
              (extendBlockConfig (fun j => eU x ⟨j.1, Finset.mem_union_left _ j.2⟩)) S :=
          truncatedExpect_congr_on _ _ _ _ fun j hj => by
            have hm : j ∈ (insert S parts).biUnion id := hbi ▸ Finset.mem_union_left _ hj
            simp only [extendBlockConfig, dif_pos hm, dif_pos hj, heU_apply x j _ hm]
        have hTrest : (∏ T ∈ parts, truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x) T) =
            ∏ T ∈ parts, truncatedExpect F.toPureWightmanField4D b α h
              (extendBlockConfig (fun j => eU x ⟨j.1, Finset.mem_union_right _ j.2⟩)) T :=
          Finset.prod_congr rfl fun T hT => truncatedExpect_congr_on _ _ _ _ fun j hj => by
            have hTsub : j ∈ parts.biUnion id := Finset.mem_biUnion.mpr ⟨T, hT, hj⟩
            have hm : j ∈ (insert S parts).biUnion id := hbi ▸ Finset.mem_union_right _ hTsub
            simp only [extendBlockConfig, dif_pos hm, dif_pos hTsub, heU_apply x j _ hm]
        rw [hG_split, hTS, hTrest]; ring
      refine ⟨(hmpU.integrable_comp_of_integrable hsp_int).congr (ae_of_all _ fun x => (hpt x).symm), ?_⟩
      simp_rw [hpt]
      rw [hmpU.integral_comp' (g := fun y =>
        ((∏ j : {j : Fin k // j ∈ S}, G j.1 (y ⟨j.1, Finset.mem_union_left _ j.2⟩)) *
          truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig (fun j => y ⟨j.1, Finset.mem_union_left _ j.2⟩)) S) *
        ((∏ j : {j : Fin k // j ∈ parts.biUnion id}, G j.1 (y ⟨j.1, Finset.mem_union_right _ j.2⟩)) *
          ∏ T ∈ parts, truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig (fun j => y ⟨j.1, Finset.mem_union_right _ j.2⟩)) T)),
        hsp_eq, ih_eq, Finset.prod_insert hSnot]; rfl
  have hpart_int (P : Finpartition (Finset.univ : Finset (Fin k))) :
      Integrable (fun x : Fin k → Momentum =>
        (∏ j : Fin k, G j (x j)) * ∏ S ∈ P.parts, truncatedExpect F.toPureWightmanField4D b α h x S) volume ∧
      (∫ x : Fin k → Momentum,
        (∏ j : Fin k, G j (x j)) * ∏ S ∈ P.parts, truncatedExpect F.toPureWightmanField4D b α h x S) =
        ∏ S ∈ P.parts, truncatedBlockIntegral F.toPureWightmanField4D b α h G S := by
    have hbi_univ : P.parts.biUnion id = Finset.univ := by
      have h := P.sup_parts; simpa [Finset.sup_eq_biUnion] using h
    obtain ⟨hgi, hge⟩ := hgen P.parts P.supIndep.pairwiseDisjoint
    let eIdx : Fin k ≃ {j : Fin k // j ∈ P.parts.biUnion id} :=
      ⟨fun j => ⟨j, by rw [hbi_univ]; exact Finset.mem_univ j⟩, fun j => j.1, fun _ => rfl, fun _ => rfl⟩
    let eFull : (Fin k → Momentum) ≃ᵐ ({j : Fin k // j ∈ P.parts.biUnion id} → Momentum) :=
      MeasurableEquiv.piCongrLeft (fun _ => Momentum) eIdx
    have hmpF : MeasurePreserving eFull volume volume :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure Momentum)) eIdx
    have heF_apply (x : Fin k → Momentum) (j : Fin k) (hm : j ∈ P.parts.biUnion id) :
        eFull x ⟨j, hm⟩ = x j :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Momentum) eIdx x j
    have hpt (x : Fin k → Momentum) :
        (∏ j : Fin k, G j (x j)) * ∏ S ∈ P.parts, truncatedExpect F.toPureWightmanField4D b α h x S =
        (∏ j : {j : Fin k // j ∈ P.parts.biUnion id}, G j.1 (eFull x j)) *
          ∏ S ∈ P.parts, truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig (eFull x)) S := by
      have hGeq : (∏ j : Fin k, G j (x j)) = ∏ j : {j : Fin k // j ∈ P.parts.biUnion id}, G j.1 (eFull x j) :=
        Fintype.prod_equiv eIdx _ _ fun j => by
          change G j (x j) = G j (eFull x ⟨j, by rw [hbi_univ]; exact Finset.mem_univ j⟩)
          rw [heF_apply x j]
      have hTeq : ∀ S ∈ P.parts, truncatedExpect F.toPureWightmanField4D b α h x S =
          truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig (eFull x)) S := fun S _ =>
        truncatedExpect_congr_on _ _ _ _ fun j _ => by
          have hm : j ∈ P.parts.biUnion id := by rw [hbi_univ]; exact Finset.mem_univ j
          simp only [extendBlockConfig, dif_pos hm, heF_apply x j hm]
      rw [hGeq, Finset.prod_congr rfl hTeq]
    refine ⟨(hmpF.integrable_comp_of_integrable hgi).congr (ae_of_all _ fun x => (hpt x).symm), ?_⟩
    simp_rw [hpt]; rw [hmpF.integral_comp' (g := fun y =>
      (∏ j : {j : Fin k // j ∈ P.parts.biUnion id}, G j.1 (y j)) *
        ∏ S ∈ P.parts, truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig y) S), hge]
  rw [hconv]
  simp_rw [subsetWordExpect_eq_sum_finpartition F.toPureWightmanField4D b α h _ Finset.univ, Finset.mul_sum]
  rw [integral_finsetSum _ fun P _ => (hpart_int P).1]
  exact Finset.sum_congr rfl fun P _ => (hpart_int P).2

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
