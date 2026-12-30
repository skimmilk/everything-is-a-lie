/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeDominoContours
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.PeierlsSeparation

/-!
# Volume-Uniform Opposite-Sign Bound and Deep-Well Peierls Thresholds at `θ = π`

Combines `latCosine_contour_prob_le` (`LatticeDominoContours`) with the torus Peierls separation
and connected-contour counting theorems (`PeierlsSeparation`, `PeierlsCounting`) to prove:

1. **Volume-uniform opposite-sign bound (`latCosine_opposite_sign_prob_le`):** for `c ≥ 6` and
   `dominoRatio κ m_γ β μ ≤ exp(-4 * c)`,
   `P.real {φ | 0 < φ p ∧ φ q ≤ 0} ≤ 2 * (128 * exp(-c))²` uniformly in `k ≥ 1` and `p, q`.
2. **Explicit threshold existence (`exists_ssb_thresholds`):** for any `m_γ > 0, β > 0, c ≥ 6, η > 0`,
   there exist `κ₀ ≥ 0` and (for each `κ ≥ κ₀`) `μ₀ ≥ max 1 (4 * κ / β²)` achieving both
   `dominoRatio κ m_γ β μ ≤ exp(-4 * c)` and barrier probability `≤ η`.
   Because `latCosineAction` carries kinetic coefficient `κ / 2`, rescaling `φ ↦ φ / √κ` makes the
   effective sine-Gordon coupling `β² / κ`; thus `κ ≥ κ₀(m_γ, β)` is the small effective-coupling
   (`β² / κ` small) fixed-cutoff lattice Peierls regime and does NOT reach `β² / κ = 4π` at `κ = 1`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- **Volume-Uniform Opposite-Sign Probability Bound (`latCosine_opposite_sign_prob_le`):**
for `c ≥ 6`, `dominoRatio κ m_γ β μ ≤ exp(-4 * c)`, and all `k ≥ 1`, `p, q : Lat2D (4 * k)`:
`P.real {φ | 0 < φ p ∧ φ q ≤ 0} ≤ 2 * (128 * exp(-c))²`. -/
theorem latCosine_opposite_sign_prob_le {k : ℕ} (hk : 1 ≤ k) {κ m_γ β μ c : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m_γ) (hβ : 0 < β) (hμ1 : 1 ≤ μ) (hμκ : 4 * κ / β ^ 2 ≤ μ)
    (hc : 6 ≤ c) (hdom : dominoRatio κ m_γ β μ ≤ Real.exp (-4 * c))
    (p q : Lat2D (4 * k)) :
    (latCosineMeasure (4 * k) κ m_γ μ β Real.pi).real {φ : LatField (4 * k) | 0 < φ p ∧ φ q ≤ 0} ≤
      2 * (128 * Real.exp (-c)) ^ 2 := by
  classical
  let P := latCosineMeasure (4 * k) κ m_γ μ β Real.pi
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_latCosineMeasure (4 * k) hκ hm μ β Real.pi
  have h4k : 4 ≤ 4 * k := by omega
  have heven : (4 * k) % 2 = 0 := by omega
  let r : ℝ := 128 * Real.exp (-c)
  have hr_pos : 0 < r := by positivity
  have hr_le_half : r ≤ 1 / 2 := by
    have he1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have he6 : (256 : ℝ) ≤ Real.exp 6 := by
      have hpow : (8 / 3 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) he1 6
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
    have hec : (256 : ℝ) ≤ Real.exp c := he6.trans (Real.exp_le_exp.mpr hc)
    dsimp only [r]; rw [Real.exp_neg]
    have hmul := mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hec) (by norm_num : (0 : ℝ) ≤ 128)
    linarith
  let smallC (m : ℕ) : Finset (Finset (DualEdge (4 * k))) :=
    (Finset.range m).biUnion fun t =>
      (Finset.univ.filter fun Γ : Finset (DualEdge (4 * k)) =>
        horizRayEdge (4 * k) (by omega) p t ∈ Γ ∧ Γ.card = m ∧ IsConnectedDual Γ) ∪
      (Finset.univ.filter fun Γ : Finset (DualEdge (4 * k)) =>
        horizRayEdge (4 * k) (by omega) q t ∈ Γ ∧ Γ.card = m ∧ IsConnectedDual Γ)
  let largeC : Finset (Finset (DualEdge (4 * k))) :=
    (canonBridgeEdges (4 * k) (by omega) p q).biUnion fun e =>
      Finset.univ.filter fun Γ : Finset (DualEdge (4 * k)) =>
        e ∈ Γ ∧ Γ.card = 2 * k ∧ IsConnectedDual Γ
  let allC : Finset (Finset (DualEdge (4 * k))) :=
    ((Finset.Ico 4 (2 * k)).biUnion smallC) ∪ largeC
  have hcover : {φ : LatField (4 * k) | 0 < φ p ∧ φ q ≤ 0} ⊆
      ⋃ Γ ∈ allC, {φ : LatField (4 * k) | ∀ e ∈ Γ, φ e.cellA * φ e.cellB ≤ 0} := by
    intro φ ⟨hp, hq⟩
    let S := Finset.univ.filter fun x : Lat2D (4 * k) => 0 < φ x
    obtain ⟨Γ, hΓ_sub, hΓ_conn, hdisj⟩ :=
      torus_peierls_separation h4k heven S (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)
        (fun h => not_lt.mpr hq (Finset.mem_filter.mp h).2)
    refine Set.mem_iUnion₂.mpr ⟨Γ, ?_, fun e he => ?_⟩
    · rcases hdisj with hsmall | hlarge
      · rcases hsmall with ⟨h4, hlt, t, ht, hor⟩
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Γ.card, Finset.mem_Ico.mpr ⟨h4, by omega⟩,
          Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht, ?_⟩⟩)
        rcases hor with hp_e | hq_e
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_e, rfl, hΓ_conn⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_e, rfl, hΓ_conn⟩)
      · rcases hlarge with ⟨hcard, e, he_br, he_Γ⟩
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he_br,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_Γ, by omega, hΓ_conn⟩⟩)
    · have hb := (Finset.mem_filter.mp (hΓ_sub he)).2
      by_cases hA : e.cellA ∈ S <;> by_cases hB : e.cellB ∈ S
      · simp [hA, hB] at hb
      · have h1 := (Finset.mem_filter.mp hA).2
        have h2 : φ e.cellB ≤ 0 := not_lt.mp fun h => hB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact mul_nonpos_of_nonneg_of_nonpos h1.le h2
      · have h1 : φ e.cellA ≤ 0 := not_lt.mp fun h => hA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have h2 := (Finset.mem_filter.mp hB).2
        exact mul_nonpos_of_nonpos_of_nonneg h1 h2.le
      · simp [hA, hB] at hb
  have h2m_le : ∀ m : ℕ, 1 ≤ m → (2 * m : ℝ) * (64 : ℝ) ^ m * Real.exp (-c * (m : ℝ)) ≤ r ^ m := fun m hm1 => by
    have h2 : 2 * m ≤ 2 ^ m := by
      clear * - hm1; induction m with
      | zero => omega
      | succ n ih =>
        by_cases hn : n = 0
        · subst hn; norm_num
        · have := ih (by omega); rw [pow_succ]; omega
    have h2R : (2 * m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h2
    calc (2 * m : ℝ) * (64 : ℝ) ^ m * Real.exp (-c * (m : ℝ))
        ≤ (2 : ℝ) ^ m * (64 : ℝ) ^ m * Real.exp (-c * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2R (by positivity)) (Real.exp_pos _).le
      _ = (128 * Real.exp (-c)) ^ m := by
          rw [mul_pow, ← Real.exp_nat_mul, ← mul_pow]; congr 1; norm_num; congr 1; ring
  have hsmall_bd : ∀ m ∈ Finset.Ico 4 (2 * k),
      (∑ Γ ∈ smallC m, P.real {φ | ∀ e ∈ Γ, φ e.cellA * φ e.cellB ≤ 0}) ≤ r ^ m := fun m hmI => by
    have hm4 : 4 ≤ m := (Finset.mem_Ico.mp hmI).1
    have hcard_sm : (smallC m).card ≤ 2 * m * 64 ^ m := by
      calc (smallC m).card
          ≤ ∑ t ∈ Finset.range m, ((Finset.univ.filter fun Γ : Finset (DualEdge (4 * k)) =>
              horizRayEdge (4 * k) (by omega) p t ∈ Γ ∧ Γ.card = m ∧ IsConnectedDual Γ) ∪
            (Finset.univ.filter fun Γ : Finset (DualEdge (4 * k)) =>
              horizRayEdge (4 * k) (by omega) q t ∈ Γ ∧ Γ.card = m ∧ IsConnectedDual Γ)).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ Finset.range m, (64 ^ m + 64 ^ m) := Finset.sum_le_sum fun t _ =>
            (Finset.card_union_le _ _).trans (add_le_add
              (card_connected_dual_le (horizRayEdge (4 * k) (by omega) p t) (by omega))
              (card_connected_dual_le (horizRayEdge (4 * k) (by omega) q t) (by omega)))
        _ = 2 * m * 64 ^ m := by simp [Finset.sum_const]; ring
    calc ∑ Γ ∈ smallC m, P.real {φ | ∀ e ∈ Γ, φ e.cellA * φ e.cellB ≤ 0}
        ≤ ∑ _Γ ∈ smallC m, Real.exp (-c * (m : ℝ)) := Finset.sum_le_sum fun Γ hΓ => by
          have hcm : Γ.card = m := by
            obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hΓ
            rcases Finset.mem_union.mp ht with h1 | h2
            · exact (Finset.mem_filter.mp h1).2.2.1
            · exact (Finset.mem_filter.mp h2).2.2.1
          rw [← hcm]; exact latCosine_contour_prob_le hk hκ hm hβ hμ1 hμκ (by linarith) hdom Γ
      _ = ((smallC m).card : ℝ) * Real.exp (-c * (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * m : ℝ) * (64 : ℝ) ^ m * Real.exp (-c * (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have : ((smallC m).card : ℝ) ≤ ((2 * m * 64 ^ m : ℕ) : ℝ) := by exact_mod_cast hcard_sm
          simpa [Nat.cast_mul, Nat.cast_pow] using this
      _ ≤ r ^ m := h2m_le m (by omega)
  have hlarge_bd : (∑ Γ ∈ largeC, P.real {φ | ∀ e ∈ Γ, φ e.cellA * φ e.cellB ≤ 0}) ≤ r ^ (2 * k) := by
    have hcard_lg : largeC.card ≤ 4 * k * 64 ^ (2 * k) := by
      calc largeC.card
          ≤ ∑ e ∈ canonBridgeEdges (4 * k) (by omega) p q,
              (Finset.univ.filter fun Γ : Finset (DualEdge (4 * k)) =>
                e ∈ Γ ∧ Γ.card = 2 * k ∧ IsConnectedDual Γ).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ canonBridgeEdges (4 * k) (by omega) p q, 64 ^ (2 * k) :=
            Finset.sum_le_sum fun e _ => card_connected_dual_le e (by omega)
        _ = (canonBridgeEdges (4 * k) (by omega) p q).card * 64 ^ (2 * k) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 4 * k * 64 ^ (2 * k) := Nat.mul_le_mul_right _ (card_canonBridgeEdges_le (4 * k) h4k heven p q)
    calc ∑ Γ ∈ largeC, P.real {φ | ∀ e ∈ Γ, φ e.cellA * φ e.cellB ≤ 0}
        ≤ ∑ _Γ ∈ largeC, Real.exp (-c * ((2 * k : ℕ) : ℝ)) := Finset.sum_le_sum fun Γ hΓ => by
          obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hΓ
          have hcm : Γ.card = 2 * k := (Finset.mem_filter.mp he).2.2.1
          rw [← hcm]; exact latCosine_contour_prob_le hk hκ hm hβ hμ1 hμκ (by linarith) hdom Γ
      _ = (largeC.card : ℝ) * Real.exp (-c * ((2 * k : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (2 * k : ℕ) : ℝ) * (64 : ℝ) ^ (2 * k) * Real.exp (-c * ((2 * k : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have : (largeC.card : ℝ) ≤ ((4 * k * 64 ^ (2 * k) : ℕ) : ℝ) := by exact_mod_cast hcard_lg
          push_cast at this ⊢; linarith
      _ ≤ r ^ (2 * k) := h2m_le (2 * k) (by omega)
  have hgeom_sum : ∑ m ∈ Finset.Ico 4 (2 * k), r ^ m ≤ 2 * r ^ 4 := by
    have hmul : (1 - r) * ∑ m ∈ Finset.Ico 4 (2 * k), r ^ m ≤ r ^ 4 := by
      by_cases hlt : 4 < 2 * k
      · rw [Finset.mul_sum]
        have htel : ∑ m ∈ Finset.Ico 4 (2 * k), (1 - r) * r ^ m = r ^ 4 - r ^ (2 * k) := by
          have h1 : ∑ m ∈ Finset.Ico 4 (2 * k), (1 - r) * r ^ m =
              ∑ m ∈ Finset.Ico 4 (2 * k), (r ^ m - r ^ (m + 1)) :=
            Finset.sum_congr rfl fun m _ => by rw [pow_succ]; ring
          rw [h1, Finset.sum_sub_distrib]
          have hshift : ∑ m ∈ Finset.Ico 4 (2 * k), r ^ (m + 1) = ∑ m ∈ Finset.Ico 5 (2 * k + 1), r ^ m := by
            refine Finset.sum_bij (fun m _ => m + 1) (fun m hm => Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hm).1; omega,
              by have := (Finset.mem_Ico.mp hm).2; omega⟩) (fun _ _ _ _ h => by omega)
              (fun n hn => ⟨n - 1, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hn).1; omega,
                by have := (Finset.mem_Ico.mp hn).2; omega⟩, by have := (Finset.mem_Ico.mp hn).1; omega⟩)
              (fun _ _ => rfl)
          rw [hshift, ← Finset.sum_Ico_consecutive (f := fun m => r ^ m) (by omega : 4 ≤ 5) (by omega : 5 ≤ 2 * k),
            ← Finset.sum_Ico_consecutive (f := fun m => r ^ m) (by omega : 5 ≤ 2 * k) (by omega : 2 * k ≤ 2 * k + 1)]
          simp; ring
        rw [htel]; linarith [pow_nonneg hr_pos.le (2 * k)]
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero]; positivity
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ico 4 (2 * k), r ^ m := Finset.sum_nonneg fun _ _ => pow_nonneg hr_pos.le _
    nlinarith
  have h1 : P.real {φ | 0 < φ p ∧ φ q ≤ 0} ≤ ∑ Γ ∈ allC, P.real {φ | ∀ e ∈ Γ, φ e.cellA * φ e.cellB ≤ 0} :=
    (MeasureTheory.measureReal_mono hcover (measure_ne_top P _)).trans (MeasureTheory.measureReal_biUnion_finset_le _ _)
  have h2 : ∑ Γ ∈ allC, P.real {φ | ∀ e ∈ Γ, φ e.cellA * φ e.cellB ≤ 0} ≤
      (∑ m ∈ Finset.Ico 4 (2 * k), ∑ Γ ∈ smallC m, P.real {φ | ∀ e ∈ Γ, φ e.cellA * φ e.cellB ≤ 0}) +
      ∑ Γ ∈ largeC, P.real {φ | ∀ e ∈ Γ, φ e.cellA * φ e.cellB ≤ 0} := by
    let g : Finset (DualEdge (4 * k)) → ℝ := fun Γ => P.real {φ | ∀ e ∈ Γ, φ e.cellA * φ e.cellB ≤ 0}
    have hg_nn : ∀ Γ, 0 ≤ g Γ := fun _ => ENNReal.toReal_nonneg
    have huni : ∀ A B : Finset (Finset (DualEdge (4 * k))), ∑ Γ ∈ A ∪ B, g Γ ≤ (∑ Γ ∈ A, g Γ) + ∑ Γ ∈ B, g Γ :=
      fun A B => by
        have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := g)
        have hnn : 0 ≤ ∑ Γ ∈ A ∩ B, g Γ := Finset.sum_nonneg fun Γ _ => hg_nn Γ
        linarith
    have hbiU : ∀ s : Finset ℕ, ∑ Γ ∈ s.biUnion smallC, g Γ ≤ ∑ m ∈ s, ∑ Γ ∈ smallC m, g Γ := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert m s hm ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hm]
        exact (huni _ _).trans (add_le_add le_rfl ih)
    exact (huni _ _).trans (add_le_add (hbiU _) le_rfl)
  have h3 : r ^ (2 * k) ≤ r ^ 2 := pow_le_pow_of_le_one hr_pos.le (by linarith) (by omega)
  have h4 : 2 * r ^ 4 ≤ r ^ 2 := by
    have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
    have hr4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
    nlinarith [sq_nonneg r]
  have hsum_sm : ∑ m ∈ Finset.Ico 4 (2 * k), ∑ Γ ∈ smallC m, P.real {φ | ∀ e ∈ Γ, φ e.cellA * φ e.cellB ≤ 0} ≤
      ∑ m ∈ Finset.Ico 4 (2 * k), r ^ m := Finset.sum_le_sum hsmall_bd
  linarith

/-- **Existence of Deep-Well Thresholds (`exists_ssb_thresholds`):**
for any `m_γ > 0`, `β > 0`, target contour exponent `c ≥ 6`, and barrier tolerance `η > 0`,
there exists `κ₀ ≥ 0` such that for every `κ ≥ κ₀`, there exists `μ₀ ≥ max 1 (4 * κ / β²)` such
that for every `μ ≥ μ₀`, BOTH `dominoRatio κ m_γ β μ ≤ exp(-4 * c)` AND
`(π / wellLowerConst m_γ β) * √μ * exp(-μ) ≤ η`. -/
theorem exists_ssb_thresholds {m_γ β c η : ℝ} (hm : 0 < m_γ) (hβ : 0 < β) (_hc : 6 ≤ c) (hη : 0 < η) :
    ∃ κ₀ : ℝ, 0 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
      ∃ μ₀ : ℝ, 1 ≤ μ₀ ∧ 4 * κ / β ^ 2 ≤ μ₀ ∧ ∀ μ : ℝ, μ₀ ≤ μ →
        dominoRatio κ m_γ β μ ≤ Real.exp (-4 * c) ∧
        (Real.pi / wellLowerConst m_γ β) * Real.sqrt μ * Real.exp (-μ) ≤ η := by
  have hlap := laplaceConst_pos hm hβ
  have hwell := wellLowerConst_pos m_γ β
  set A₂ : ℝ := (laplaceConst m_γ β / wellLowerConst m_γ β) ^ 2
  have hA₂ : 0 < A₂ := by positivity
  set target : ℝ := Real.exp (-4 * c)
  have htarget : 0 < target := Real.exp_pos _
  set κ₀ : ℝ := max 0 ((2 * β ^ 2 / Real.pi ^ 2) * (Real.log (2 * A₂ / target) + 1))
  refine ⟨κ₀, le_max_left _ _, fun κ hκ => ?_⟩
  have hκ_term : Real.exp (-(κ / 2) * (Real.pi / β) ^ 2) * A₂ ≤ target / 2 := by
    have hlog : Real.log (2 * A₂ / target) < (κ / 2) * (Real.pi / β) ^ 2 := by
      have h1 : (2 * β ^ 2 / Real.pi ^ 2) * (Real.log (2 * A₂ / target) + 1) ≤ κ := (le_max_right _ _).trans hκ
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (Real.pi / β) ^ 2 / 2)
      have hrew : (2 * β ^ 2 / Real.pi ^ 2) * (Real.log (2 * A₂ / target) + 1) * ((Real.pi / β) ^ 2 / 2) =
          Real.log (2 * A₂ / target) + 1 := by
        rw [div_pow]; field_simp [Real.pi_pos.ne', hβ.ne']
      linarith
    have hexp : 2 * A₂ / target ≤ Real.exp ((κ / 2) * (Real.pi / β) ^ 2) := by
      rw [← Real.exp_log (by positivity : 0 < 2 * A₂ / target)]
      exact Real.exp_le_exp.mpr hlog.le
    rw [neg_mul, Real.exp_neg]
    have hinv := inv_anti₀ (by positivity) hexp
    have hmul := mul_le_mul_of_nonneg_right hinv hA₂.le
    refine hmul.trans_eq ?_; field_simp [hA₂.ne', htarget.ne']
  set A₁ : ℝ := 2 * Real.pi * laplaceConst m_γ β / (wellLowerConst m_γ β) ^ 2
  set B₁ : ℝ := Real.pi / wellLowerConst m_γ β
  have hA₁ : 0 < A₁ := by positivity
  have hB₁ : 0 < B₁ := by positivity
  set eps : ℝ := min (target / (2 * A₁)) (η / B₁)
  have heps : 0 < eps := lt_min (by positivity) (by positivity)
  set μ₀ : ℝ := max (max 1 (4 * κ / β ^ 2)) (2 * (Real.log (2 / eps) + 1))
  refine ⟨μ₀, (le_max_left 1 _).trans (le_max_left _ _), (le_max_right 1 _).trans (le_max_left _ _), fun μ hμ => ?_⟩
  have hμ1 : 1 ≤ μ := ((le_max_left 1 _).trans (le_max_left _ _)).trans hμ
  have hsqrt_exp : Real.sqrt μ * Real.exp (-μ) ≤ eps := by
    have hsq : Real.sqrt μ ≤ μ := by
      have : Real.sqrt μ ≤ Real.sqrt (μ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    have hex1 : μ / 2 ≤ Real.exp (μ / 2) := by linarith [Real.add_one_le_exp (μ / 2)]
    have hlog : Real.log (2 / eps) < μ / 2 := by
      have := (le_max_right _ _).trans hμ; linarith
    have hex2 : 2 / eps ≤ Real.exp (μ / 2) := by
      rw [← Real.exp_log (by positivity : 0 < 2 / eps)]
      exact Real.exp_le_exp.mpr hlog.le
    calc Real.sqrt μ * Real.exp (-μ)
        ≤ (2 * Real.exp (μ / 2)) * Real.exp (-μ) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 2 * Real.exp (-(μ / 2)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ = 2 * (Real.exp (μ / 2))⁻¹ := by rw [Real.exp_neg]
      _ ≤ 2 * (2 / eps)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hex2) zero_le_two
      _ = eps := by field_simp [heps.ne']
  constructor
  · unfold dominoRatio
    have h1 : A₁ * (Real.sqrt μ * Real.exp (-μ)) ≤ target / 2 := by
      refine (mul_le_mul_of_nonneg_left (hsqrt_exp.trans (min_le_left _ _)) hA₁.le).trans_eq ?_
      field_simp [hA₁.ne']
    dsimp only [A₁, A₂, target] at h1 hκ_term ⊢
    linarith
  · have h2 : B₁ * (Real.sqrt μ * Real.exp (-μ)) ≤ η := by
      have := mul_le_mul_of_nonneg_left (hsqrt_exp.trans (min_le_right _ _)) hB₁.le
      rwa [mul_div_cancel₀ _ hB₁.ne'] at this
    dsimp only [B₁] at h2 ⊢; linarith

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
