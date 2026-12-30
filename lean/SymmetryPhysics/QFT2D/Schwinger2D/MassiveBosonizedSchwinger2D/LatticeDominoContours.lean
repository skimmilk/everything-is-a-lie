/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeSingleSiteBounds
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.PeierlsCounting

/-!
# Volume-Uniform Dual-Edge Contour Suppression via 2D Domino Chessboard Bounds

Combines the 2D horizontal-domino chessboard inequality (`latCosine_chessboard_domino`), the
2D domino-flip and shifted well bounds (`LatticeLaplaceBounds`), and the four lattice symmetries
(identity, `x`-shift by 1, coordinate swap, and shift+swap) to prove volume-uniform Peierls
contour suppression at `θ = π`:
- `dominoRatio κ m_γ β μ`: dimensionless per-domino ratio in which `exp(μ)` and `1 / (β √μ)`
  cancel identically;
- `latCosine_contour_prob_le`: if `dominoRatio κ m_γ β μ ≤ exp(-4 * c)`, then for every `k ≥ 1`
  and every dual-edge set `Γ : Finset (DualEdge (4 * k))`,
  `P.real {φ | ∀ e ∈ Γ, φ e.cellA * φ e.cellB ≤ 0} ≤ exp(-c * Γ.card)`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- Dimensionless per-domino contour suppression ratio (in which both `exp(μ)` and `1/(β√μ)`
cancel identically between the domino-flip integral and `I_well²`). -/
def dominoRatio (κ m_γ β μ : ℝ) : ℝ :=
  (2 * Real.pi * laplaceConst m_γ β / (wellLowerConst m_γ β) ^ 2) * Real.sqrt μ * Real.exp (-μ) +
    Real.exp (-(κ / 2) * (Real.pi / β) ^ 2) * (laplaceConst m_γ β / wellLowerConst m_γ β) ^ 2

lemma dominoRatio_pos {κ m_γ β μ : ℝ} (hm : 0 < m_γ) (hβ : 0 < β) (hμ : 0 < μ) :
    0 < dominoRatio κ m_γ β μ := by
  unfold dominoRatio
  have h1 := laplaceConst_pos hm hβ; have h2 := wellLowerConst_pos m_γ β
  positivity

/-- Exact product of 2D domino integrals on `LatField (4 * k)`. -/
private lemma integral_domino_prod_lat {k : ℕ} (f : ℝ × ℝ → ℝ) :
    ∫ φ : LatField (4 * k),
        (∏ q : Fin (2 * k) × Fin (4 * k),
          f (φ (⟨2 * q.1.1, by omega⟩, q.2), φ (⟨2 * q.1.1 + 1, by omega⟩, q.2))) =
      (∫ p : ℝ × ℝ, f p ∂(volume.prod volume)) ^ ((2 * k) * (4 * k)) := by
  have hpair : ∀ n : ℕ, ∫ p : Fin n → ℝ × ℝ, (∏ i : Fin n, f (p i)) =
      (∫ q : ℝ × ℝ, f q ∂(volume.prod volume)) ^ n := by
    intro n; induction n with
    | zero =>
      simp [Measure.real_def, show (volume : Measure (Fin 0 → ℝ × ℝ)) = Measure.pi (fun _ => volume) from rfl]
    | succ n ih =>
      let e1 : (Fin (n + 1) → ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (Fin n → ℝ × ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ => ℝ × ℝ) 0
      have hmp1 : MeasurePreserving e1 volume (volume.prod volume) :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ => ℝ × ℝ) 0
      rw [← hmp1.symm.integral_comp' (f := e1.symm)]
      have hrew : (fun z : (ℝ × ℝ) × (Fin n → ℝ × ℝ) => ∏ i : Fin (n + 1), f (e1.symm z i)) =
          fun z => f z.1 * ∏ j : Fin n, f (z.2 j) := funext fun ⟨q, u⟩ => by
        rw [Fin.prod_univ_succ]; simp [e1]
      rw [hrew, integral_prod_mul (f := f) (g := fun u : Fin n → ℝ × ℝ => ∏ j : Fin n, f (u j)),
        ih, pow_succ', Measure.volume_eq_prod ℝ ℝ]
  let EvenIdx := {x : Lat2D (4 * k) // x.1.1 % 2 = 0}
  let OddIdx := {x : Lat2D (4 * k) // ¬ x.1.1 % 2 = 0}
  let DIdx := Fin (2 * k) × Fin (4 * k)
  let eEven : EvenIdx ≃ DIdx :=
    { toFun := fun ⟨⟨i, j⟩, _⟩ => (⟨i.1 / 2, by omega⟩, j)
      invFun := fun ⟨a, j⟩ => ⟨(⟨2 * a.1, by omega⟩, j), by dsimp; omega⟩
      left_inv := fun ⟨⟨i, j⟩, hi⟩ => by apply Subtype.ext; apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp at hi ⊢; omega
      right_inv := fun ⟨a, j⟩ => by apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp; omega }
  let eOdd : OddIdx ≃ DIdx :=
    { toFun := fun ⟨⟨i, j⟩, _⟩ => (⟨i.1 / 2, by omega⟩, j)
      invFun := fun ⟨a, j⟩ => ⟨(⟨2 * a.1 + 1, by omega⟩, j), by dsimp; omega⟩
      left_inv := fun ⟨⟨i, j⟩, hi⟩ => by apply Subtype.ext; apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp at hi ⊢; omega
      right_inv := fun ⟨a, j⟩ => by apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp; omega }
  let eqvD : DIdx ≃ Fin ((2 * k) * (4 * k)) := (Fintype.equivFinOfCardEq (by simp [DIdx]))
  let sp : LatField (4 * k) ≃ᵐ (EvenIdx → ℝ) × (OddIdx → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Lat2D (4 * k) => ℝ) (fun x : Lat2D (4 * k) => x.1.1 % 2 = 0)
  have hmp_sp : MeasurePreserving sp (volume : Measure (LatField (4 * k)))
      ((volume : Measure (EvenIdx → ℝ)).prod (volume : Measure (OddIdx → ℝ))) := by
    convert MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Lat2D (4 * k) => ℝ)
      (fun x : Lat2D (4 * k) => x.1.1 % 2 = 0)
    · rfl
    · exact (Measure.volume_eq_prod (EvenIdx → ℝ) (OddIdx → ℝ)).symm
  let eE : (EvenIdx → ℝ) ≃ᵐ (Fin ((2 * k) * (4 * k)) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) (eEven.trans eqvD)
  let eO : (OddIdx → ℝ) ≃ᵐ (Fin ((2 * k) * (4 * k)) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) (eOdd.trans eqvD)
  let eArr : (Fin ((2 * k) * (4 * k)) → ℝ × ℝ) ≃ᵐ
      (Fin ((2 * k) * (4 * k)) → ℝ) × (Fin ((2 * k) * (4 * k)) → ℝ) :=
    MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin ((2 * k) * (4 * k)))
  let E : LatField (4 * k) ≃ᵐ (Fin ((2 * k) * (4 * k)) → ℝ × ℝ) :=
    (sp.trans (eE.prodCongr eO)).trans eArr.symm
  have hmp_E : MeasurePreserving E volume volume := by
    have hE1 : MeasurePreserving eE volume volume :=
      MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) (eEven.trans eqvD)
    have hO1 : MeasurePreserving eO volume volume :=
      MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) (eOdd.trans eqvD)
    have hArr : MeasurePreserving eArr volume (volume.prod volume) := by
      convert MeasureTheory.volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin ((2 * k) * (4 * k)))
      · rfl
      · exact (Measure.volume_eq_prod _ _).symm
    exact hArr.symm.comp ((hE1.prod hO1).comp hmp_sp)
  rw [← hmp_E.symm.integral_comp' (f := E.symm)]
  have hrew : (fun p : Fin ((2 * k) * (4 * k)) → ℝ × ℝ =>
        ∏ q : DIdx, f (E.symm p (⟨2 * q.1.1, by omega⟩, q.2), E.symm p (⟨2 * q.1.1 + 1, by omega⟩, q.2))) =
      fun p => ∏ i : Fin ((2 * k) * (4 * k)), f (p i) := funext fun p => by
    refine Fintype.prod_equiv eqvD _ _ fun q => ?_
    congr 1; apply Prod.ext
    · have h1 : E.symm p (eEven.symm q).1 = (p (eqvD q)).1 := by
        change sp.symm (eE.symm (fun i => (p i).1), eO.symm (fun i => (p i).2)) (eEven.symm q).1 = _
        have hsp : sp.symm (eE.symm (fun i => (p i).1), eO.symm (fun i => (p i).2)) (eEven.symm q).1 =
            eE.symm (fun i => (p i).1) (eEven.symm q) :=
          congrArg (fun r : (EvenIdx → ℝ) × (OddIdx → ℝ) => r.1 (eEven.symm q))
            (sp.apply_symm_apply (eE.symm (fun i => (p i).1), eO.symm (fun i => (p i).2)))
        rw [hsp]; simp [eE, MeasurableEquiv.piCongrLeft]
      exact h1
    · have h2 : E.symm p (eOdd.symm q).1 = (p (eqvD q)).2 := by
        change sp.symm (eE.symm (fun i => (p i).1), eO.symm (fun i => (p i).2)) (eOdd.symm q).1 = _
        have hsp : sp.symm (eE.symm (fun i => (p i).1), eO.symm (fun i => (p i).2)) (eOdd.symm q).1 =
            eO.symm (fun i => (p i).2) (eOdd.symm q) :=
          congrArg (fun r : (EvenIdx → ℝ) × (OddIdx → ℝ) => r.2 (eOdd.symm q))
            (sp.apply_symm_apply (eE.symm (fun i => (p i).1), eO.symm (fun i => (p i).2)))
        rw [hsp]; simp [eO, MeasurableEquiv.piCongrLeft]
      exact h2
  rw [hrew, hpair]

/-- Single-orientation (`o = 0`, even-col horizontal) domino contour bound via `latCosine_chessboard_domino`. -/
private lemma latCosine_orient0_prob_le {k : ℕ} (hk : 1 ≤ k) {κ m_γ β μ : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m_γ) (hβ : 0 < β) (hμ1 : 1 ≤ μ) (hμκ : 4 * κ / β ^ 2 ≤ μ)
    (S₀ : Finset (Fin (2 * k) × Fin (4 * k))) :
    (latCosineMeasure (4 * k) κ m_γ μ β Real.pi).real
        {φ : LatField (4 * k) | ∀ q ∈ S₀,
          φ (⟨2 * q.1.1, by omega⟩, q.2) * φ (⟨2 * q.1.1 + 1, by omega⟩, q.2) ≤ 0} ≤
      (dominoRatio κ m_γ β μ) ^ S₀.card := by
  have hμ_pos : 0 < μ := by linarith
  have hZ := latCosineZ_pos (4 * k) hκ hm μ β Real.pi
  let M : ℕ := (2 * k) * (4 * k)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have h2M_card : Fintype.card (Lat2D (4 * k)) = 2 * M := by simp [Lat2D, M]; ring
  let indFlip : ℝ → ℝ → ℝ := fun u v => if u * v ≤ 0 then 1 else 0
  let d : Fin (2 * k) × Fin (4 * k) → ℝ → ℝ → ℝ := fun q u v => if q ∈ S₀ then indFlip u v else 1
  have hind_meas : Measurable (fun p : ℝ × ℝ => indFlip p.1 p.2) :=
    Measurable.ite (measurableSet_le (measurable_fst.mul measurable_snd) measurable_const)
      measurable_const measurable_const
  have hcb := latCosine_chessboard_domino hk hκ hm μ β Real.pi d
    (fun q => by dsimp [d]; split_ifs <;> [exact hind_meas; exact measurable_const])
    (fun q u v => by dsimp [d, indFlip]; split_ifs <;> norm_num)
    (fun q u v => by dsimp [d, indFlip]; rw [mul_comm u v])
    (fun q => ⟨1, fun u v => by dsimp [d, indFlip]; split_ifs <;> norm_num⟩)
  let E : Set (LatField (4 * k)) := {φ | ∀ q ∈ S₀,
    φ (⟨2 * q.1.1, by omega⟩, q.2) * φ (⟨2 * q.1.1 + 1, by omega⟩, q.2) ≤ 0}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋂ q ∈ S₀, {φ : LatField (4 * k) |
        φ (⟨2 * q.1.1, by omega⟩, q.2) * φ (⟨2 * q.1.1 + 1, by omega⟩, q.2) ≤ 0} := by
      ext φ; simp [E]
    rw [heq]; exact Finset.measurableSet_biInter S₀ fun q _ =>
      measurableSet_le ((measurable_pi_apply ((⟨2 * q.1.1, by omega⟩, q.2) : Lat2D (4 * k))).mul
        (measurable_pi_apply ((⟨2 * q.1.1 + 1, by omega⟩, q.2) : Lat2D (4 * k)))) measurable_const
  have hprod_ind : ∀ φ : LatField (4 * k),
      (∏ p : Fin (2 * k) × Fin (4 * k),
        d p (φ (⟨2 * p.1.1, by omega⟩, p.2)) (φ (⟨2 * p.1.1 + 1, by omega⟩, p.2))) =
      E.indicator (fun _ => (1 : ℝ)) φ := fun φ => by
    by_cases hφ : φ ∈ E
    · rw [Set.indicator_of_mem hφ]
      exact Finset.prod_eq_one fun q _ => by
        dsimp [d, indFlip]; split_ifs with hq huv
        · rfl
        · exact absurd (hφ q hq) huv
        · rfl
    · rw [Set.indicator_of_notMem hφ]
      simp only [E, Set.mem_ofPred_eq, not_forall] at hφ
      obtain ⟨q, hq, hnot⟩ := hφ
      exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [d, indFlip, hq, hnot])
  have hprob_eq : (latCosineMeasure (4 * k) κ m_γ μ β Real.pi).real E =
      (∫ φ : LatField (4 * k), E.indicator (fun _ => (1 : ℝ)) φ * latCosineWeight κ m_γ μ β Real.pi φ) /
        latCosineZ (4 * k) κ m_γ μ β Real.pi := by
    have h1 : (latCosineMeasure (4 * k) κ m_γ μ β Real.pi).real E =
        ∫ φ : LatField (4 * k), E.indicator (fun _ => (1 : ℝ)) φ ∂latCosineMeasure (4 * k) κ m_γ μ β Real.pi := by
      rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_one]
    rw [h1]; unfold latCosineMeasure
    rw [integral_withDensity_eq_integral_toReal_smul
      (((continuous_latCosineWeight _ _ _ _ _).div_const _).measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have heq : (fun φ : LatField (4 * k) => (ENNReal.ofReal (latCosineWeight κ m_γ μ β Real.pi φ /
          latCosineZ (4 * k) κ m_γ μ β Real.pi)).toReal • E.indicator (fun _ => (1 : ℝ)) φ) =
        fun φ => (E.indicator (fun _ => (1 : ℝ)) φ * latCosineWeight κ m_γ μ β Real.pi φ) /
          latCosineZ (4 * k) κ m_γ μ β Real.pi := funext fun φ => by
      rw [ENNReal.toReal_ofReal (div_nonneg (latCosineWeight_pos _ _ _ _ _ _).le hZ.le), smul_eq_mul]; ring
    rw [heq, integral_div]
  let I_all_dom : ℝ := ∫ φ : LatField (4 * k),
    (∏ q : Fin (2 * k) × Fin (4 * k),
      indFlip (φ (⟨2 * q.1.1, by omega⟩, q.2)) (φ (⟨2 * q.1.1 + 1, by omega⟩, q.2))) *
    latCosineWeight κ m_γ μ β Real.pi φ
  have hrhs_eq : (∏ p : Fin (2 * k) × Fin (4 * k), ∫ φ : LatField (4 * k),
        (∏ q : Fin (2 * k) × Fin (4 * k),
          d p (φ (⟨2 * q.1.1, by omega⟩, q.2)) (φ (⟨2 * q.1.1 + 1, by omega⟩, q.2))) *
        latCosineWeight κ m_γ μ β Real.pi φ) =
      I_all_dom ^ S₀.card * (latCosineZ (4 * k) κ m_γ μ β Real.pi) ^ (M - S₀.card) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p => p ∈ S₀)]
    have hf1 : Finset.univ.filter (fun p => p ∈ S₀) = S₀ := by ext p; simp
    have hf2_card : (Finset.univ.filter (fun p : Fin (2 * k) × Fin (4 * k) => p ∉ S₀)).card = M - S₀.card := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * k) × Fin (4 * k)))) (p := fun p => p ∈ S₀)
      rw [hf1, Finset.card_univ] at hsum
      have hcardM : Fintype.card (Fin (2 * k) × Fin (4 * k)) = M := by simp [M]
      omega
    rw [hf1]; congr 1
    · have h1 : ∀ p ∈ S₀, ∫ φ : LatField (4 * k),
          (∏ q : Fin (2 * k) × Fin (4 * k),
            d p (φ (⟨2 * q.1.1, by omega⟩, q.2)) (φ (⟨2 * q.1.1 + 1, by omega⟩, q.2))) *
          latCosineWeight κ m_γ μ β Real.pi φ = I_all_dom := fun p hp =>
        integral_congr_ae (Eventually.of_forall fun φ => by simp [d, hp])
      rw [Finset.prod_congr rfl h1, Finset.prod_const]
    · have h2 : ∀ p ∈ Finset.univ.filter (fun p : Fin (2 * k) × Fin (4 * k) => p ∉ S₀),
          ∫ φ : LatField (4 * k),
            (∏ q : Fin (2 * k) × Fin (4 * k),
              d p (φ (⟨2 * q.1.1, by omega⟩, q.2)) (φ (⟨2 * q.1.1 + 1, by omega⟩, q.2))) *
            latCosineWeight κ m_γ μ β Real.pi φ = latCosineZ (4 * k) κ m_γ μ β Real.pi := fun p hp =>
        integral_congr_ae (Eventually.of_forall fun φ => by simp [d, (Finset.mem_filter.mp hp).2])
      rw [Finset.prod_congr rfl h2, Finset.prod_const, hf2_card]
  simp_rw [hprod_ind] at hcb; rw [hrhs_eq] at hcb
  let fFlip : ℝ × ℝ → ℝ := fun p => if p.1 * p.2 ≤ 0 then
    Real.exp (-(κ / 2) * (p.1 - p.2) ^ 2 - shiftedCosPot m_γ μ β p.1 - shiftedCosPot m_γ μ β p.2) else 0
  have hall_le : Real.exp (-((2 * M : ℕ) : ℝ) * μ) * I_all_dom ≤
      (∫ p : ℝ × ℝ, fFlip p ∂(volume.prod volume)) ^ M := by
    rw [← integral_const_mul, ← integral_domino_prod_lat fFlip]
    have hlhs_int : Integrable (fun φ : LatField (4 * k) =>
        Real.exp (-((2 * M : ℕ) : ℝ) * μ) *
          ((∏ q : Fin (2 * k) × Fin (4 * k),
            indFlip (φ (⟨2 * q.1.1, by omega⟩, q.2)) (φ (⟨2 * q.1.1 + 1, by omega⟩, q.2))) *
          latCosineWeight κ m_γ μ β Real.pi φ)) volume := by
      refine ((integrable_latCosineWeight (N := 4 * k) hκ hm μ β Real.pi).const_mul
          (Real.exp (-((2 * M : ℕ) : ℝ) * μ))).mono' ?_
        (Eventually.of_forall fun φ => ?_)
      · exact (measurable_const.mul ((Finset.measurable_prod (Finset.univ : Finset (Fin (2 * k) × Fin (4 * k))) fun q _ =>
          hind_meas.comp ((measurable_pi_apply ((⟨2 * q.1.1, by omega⟩, q.2) : Lat2D (4 * k))).prodMk
            (measurable_pi_apply ((⟨2 * q.1.1 + 1, by omega⟩, q.2) : Lat2D (4 * k))))).mul
          (continuous_latCosineWeight _ _ _ _ _).measurable)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (Finset.prod_nonneg fun _ _ => by dsimp [indFlip]; split_ifs <;> norm_num)
            (latCosineWeight_pos _ _ _ _ _ _).le))]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact mul_le_of_le_one_left (latCosineWeight_pos _ _ _ _ _ _).le
          (Finset.prod_le_one (fun _ _ => by dsimp [indFlip]; split_ifs <;> norm_num)
            (fun _ _ => by dsimp [indFlip]; split_ifs <;> norm_num))
    have heven_bij : ∀ (g : Lat2D (4 * k) → ℝ),
        ∑ x ∈ Finset.univ.filter (fun x : Lat2D (4 * k) => x.1.1 % 2 = 0), g x =
          ∑ q : Fin (2 * k) × Fin (4 * k), g (⟨2 * q.1.1, by omega⟩, q.2) := fun g => by
      symm
      refine Finset.sum_bij (fun (q : Fin (2 * k) × Fin (4 * k)) _ => (⟨2 * q.1.1, by omega⟩, q.2))
        (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun q₁ _ q₂ _ heq => by
          have h1 := congrArg (fun x : Lat2D (4 * k) => x.1.1) heq
          have h2 := congrArg Prod.snd heq; dsimp at h1 h2; exact Prod.ext (Fin.ext (by omega)) h2)
        (fun x hx => ⟨(⟨x.1.1 / 2, by have := x.1.2; omega⟩, x.2), Finset.mem_univ _, by
          have hmod := (Finset.mem_filter.mp hx).2; apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp; omega⟩)
        (fun _ _ => rfl)
    have hodd_bij : ∀ (g : Lat2D (4 * k) → ℝ),
        ∑ x ∈ Finset.univ.filter (fun x : Lat2D (4 * k) => ¬ x.1.1 % 2 = 0), g x =
          ∑ q : Fin (2 * k) × Fin (4 * k), g (⟨2 * q.1.1 + 1, by omega⟩, q.2) := fun g => by
      symm
      refine Finset.sum_bij (fun (q : Fin (2 * k) × Fin (4 * k)) _ => (⟨2 * q.1.1 + 1, by omega⟩, q.2))
        (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun q₁ _ q₂ _ heq => by
          have h1 := congrArg (fun x : Lat2D (4 * k) => x.1.1) heq
          have h2 := congrArg Prod.snd heq; dsimp at h1 h2; exact Prod.ext (Fin.ext (by omega)) h2)
        (fun x hx => ⟨(⟨x.1.1 / 2, by have := x.1.2; omega⟩, x.2), Finset.mem_univ _, by
          have hmod := (Finset.mem_filter.mp hx).2; apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp; omega⟩)
        (fun _ _ => rfl)
    have hrhs_int : Integrable (fun φ : LatField (4 * k) =>
        ∏ q : Fin (2 * k) × Fin (4 * k),
          fFlip (φ (⟨2 * q.1.1, by omega⟩, q.2), φ (⟨2 * q.1.1 + 1, by omega⟩, q.2))) volume := by
      have hfFlip_meas : Measurable fFlip := by
        unfold fFlip
        exact Measurable.ite (measurableSet_le (measurable_fst.mul measurable_snd) measurable_const)
          (by unfold shiftedCosPot; fun_prop) measurable_const
      have hdom := integrable_fintype_prod_real (ι := Lat2D (4 * k))
        (fun _ t => Real.exp (-shiftedCosPot m_γ μ β t))
        (fun _ => integrable_exp_neg_shiftedCosPot hm hμ_pos.le β)
      refine hdom.mono' (Finset.measurable_prod _ fun q _ =>
        hfFlip_meas.comp ((measurable_pi_apply ((⟨2 * q.1.1, by omega⟩, q.2) : Lat2D (4 * k))).prodMk
          (measurable_pi_apply ((⟨2 * q.1.1 + 1, by omega⟩, q.2) : Lat2D (4 * k))))).aestronglyMeasurable
        (Eventually.of_forall fun φ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => by
        dsimp [fFlip]; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl])]
      have hpair_prod : ∏ x : Lat2D (4 * k), Real.exp (-shiftedCosPot m_γ μ β (φ x)) =
          ∏ q : Fin (2 * k) × Fin (4 * k),
            (Real.exp (-shiftedCosPot m_γ μ β (φ (⟨2 * q.1.1, by omega⟩, q.2))) *
             Real.exp (-shiftedCosPot m_γ μ β (φ (⟨2 * q.1.1 + 1, by omega⟩, q.2)))) := by
        rw [← Real.exp_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun x : Lat2D (4 * k) => x.1.1 % 2 = 0), heven_bij, hodd_bij, ← Finset.sum_add_distrib, Real.exp_sum]
        exact Finset.prod_congr rfl fun q _ => Real.exp_add _ _
      rw [hpair_prod]
      refine Finset.prod_le_prod (fun _ _ => by dsimp [fFlip]; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]) fun q _ => ?_
      dsimp only [fFlip]; split_ifs
      · rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by
          nlinarith [sq_nonneg (φ (⟨2 * q.1.1, by omega⟩, q.2) - φ (⟨2 * q.1.1 + 1, by omega⟩, q.2))])
      · positivity
    refine integral_mono hlhs_int hrhs_int fun φ => ?_
    by_cases hall_ok : ∀ q : Fin (2 * k) × Fin (4 * k),
        φ (⟨2 * q.1.1, by omega⟩, q.2) * φ (⟨2 * q.1.1 + 1, by omega⟩, q.2) ≤ 0
    · have hpr1 : (∏ q : Fin (2 * k) × Fin (4 * k),
          indFlip (φ (⟨2 * q.1.1, by omega⟩, q.2)) (φ (⟨2 * q.1.1 + 1, by omega⟩, q.2))) = 1 :=
        Finset.prod_eq_one fun q _ => by simp [indFlip, hall_ok q]
      rw [hpr1, one_mul]
      have hrhs_exp : (∏ q : Fin (2 * k) × Fin (4 * k),
            fFlip (φ (⟨2 * q.1.1, by omega⟩, q.2), φ (⟨2 * q.1.1 + 1, by omega⟩, q.2))) =
          Real.exp (-(κ / 2) * ∑ q : Fin (2 * k) × Fin (4 * k),
              (φ (⟨2 * q.1.1, by omega⟩, q.2) - φ (⟨2 * q.1.1 + 1, by omega⟩, q.2)) ^ 2 -
            ∑ x : Lat2D (4 * k), shiftedCosPot m_γ μ β (φ x)) := by
        have h1 : ∀ q : Fin (2 * k) × Fin (4 * k),
            fFlip (φ (⟨2 * q.1.1, by omega⟩, q.2), φ (⟨2 * q.1.1 + 1, by omega⟩, q.2)) =
              Real.exp (-(κ / 2) * (φ (⟨2 * q.1.1, by omega⟩, q.2) - φ (⟨2 * q.1.1 + 1, by omega⟩, q.2)) ^ 2 -
                shiftedCosPot m_γ μ β (φ (⟨2 * q.1.1, by omega⟩, q.2)) -
                shiftedCosPot m_γ μ β (φ (⟨2 * q.1.1 + 1, by omega⟩, q.2))) := fun q => if_pos (hall_ok q)
        simp_rw [h1, ← Real.exp_sum]; congr 1
        have hsum_pot : ∑ x : Lat2D (4 * k), shiftedCosPot m_γ μ β (φ x) =
            ∑ q : Fin (2 * k) × Fin (4 * k),
              (shiftedCosPot m_γ μ β (φ (⟨2 * q.1.1, by omega⟩, q.2)) +
               shiftedCosPot m_γ μ β (φ (⟨2 * q.1.1 + 1, by omega⟩, q.2))) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun x : Lat2D (4 * k) => x.1.1 % 2 = 0), heven_bij, hodd_bij, ← Finset.sum_add_distrib]
        rw [hsum_pot, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun q _ => by ring
      rw [hrhs_exp]; unfold latCosineWeight latCosineAction; rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hkin_dom : (κ / 2) * ∑ q : Fin (2 * k) × Fin (4 * k),
            (φ (⟨2 * q.1.1, by omega⟩, q.2) - φ (⟨2 * q.1.1 + 1, by omega⟩, q.2)) ^ 2 ≤
          latKinAction κ φ := by
        unfold latKinAction
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have hsub_sum : ∑ q : Fin (2 * k) × Fin (4 * k),
              (φ (⟨2 * q.1.1, by omega⟩, q.2) - φ (⟨2 * q.1.1 + 1, by omega⟩, q.2)) ^ 2 ≤
            ∑ x : Lat2D (4 * k), (φ (finSuccMod x.1, x.2) - φ x) ^ 2 := by
          have heq_even : ∑ q : Fin (2 * k) × Fin (4 * k),
                (φ (⟨2 * q.1.1, by omega⟩, q.2) - φ (⟨2 * q.1.1 + 1, by omega⟩, q.2)) ^ 2 =
              ∑ x ∈ Finset.univ.filter (fun x : Lat2D (4 * k) => x.1.1 % 2 = 0),
                (φ (finSuccMod x.1, x.2) - φ x) ^ 2 := by
            rw [heven_bij]; refine Finset.sum_congr rfl fun q _ => ?_
            have hs : finSuccMod (⟨2 * q.1.1, by omega⟩ : Fin (4 * k)) = ⟨2 * q.1.1 + 1, by omega⟩ := by
              apply Fin.ext; dsimp [finSuccMod]; rw [Nat.mod_eq_of_lt (by omega)]
            rw [hs]; ring
          rw [heq_even]; exact Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
        have hvert_nn : 0 ≤ ∑ x : Lat2D (4 * k), (φ (x.1, finSuccMod x.2) - φ x) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [Finset.sum_add_distrib]; linarith
      have hpot_sum : ∑ x : Lat2D (4 * k), shiftedCosPot m_γ μ β (φ x) =
          (∑ x : Lat2D (4 * k), cosineSitePot m_γ μ β Real.pi (φ x)) + ((2 * M : ℕ) : ℝ) * μ := by
        simp_rw [shiftedCosPot_eq]; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          h2M_card, nsmul_eq_mul]
      linarith
    · push Not at hall_ok; obtain ⟨q, hq⟩ := hall_ok
      have hpr0 : (∏ q : Fin (2 * k) × Fin (4 * k),
          indFlip (φ (⟨2 * q.1.1, by omega⟩, q.2)) (φ (⟨2 * q.1.1 + 1, by omega⟩, q.2))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ q) (by simp [indFlip, not_le.mpr hq])
      rw [hpr0, zero_mul, mul_zero]
      exact Finset.prod_nonneg fun _ _ => by dsimp [fFlip]; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
  have hflip_le := integral_domino_flip_le hκ hm hβ hμ1
  have hZ_low := latCosineZ_shifted_ge (4 * k) hκ hm hβ hμ1 hμκ
  rw [h2M_card, pow_mul] at hZ_low
  have hratio_eq : (2 * ((Real.pi / β) * Real.exp (-μ)) * (laplaceConst m_γ β / (β * Real.sqrt μ)) +
        Real.exp (-(κ / 2) * (Real.pi / β) ^ 2) * (laplaceConst m_γ β / (β * Real.sqrt μ)) ^ 2) /
      (wellLowerConst m_γ β / (β * Real.sqrt μ)) ^ 2 = dominoRatio κ m_γ β μ := by
    unfold dominoRatio
    have h1 := (wellLowerConst_pos m_γ β).ne'; have h2 := hβ.ne'; have h3 := (Real.sqrt_pos.mpr hμ_pos).ne'
    field_simp [h1, h2, h3]
  have hdom_div : I_all_dom / latCosineZ (4 * k) κ m_γ μ β Real.pi ≤ (dominoRatio κ m_γ β μ) ^ M := by
    have heq : I_all_dom / latCosineZ (4 * k) κ m_γ μ β Real.pi =
        (Real.exp (-((2 * M : ℕ) : ℝ) * μ) * I_all_dom) /
          (Real.exp (-((2 * M : ℕ) : ℝ) * μ) * latCosineZ (4 * k) κ m_γ μ β Real.pi) := by
      field_simp [(Real.exp_pos _).ne', hZ.ne']
    rw [heq]
    have hnum_le : Real.exp (-((2 * M : ℕ) : ℝ) * μ) * I_all_dom ≤
        (2 * ((Real.pi / β) * Real.exp (-μ)) * (laplaceConst m_γ β / (β * Real.sqrt μ)) +
          Real.exp (-(κ / 2) * (Real.pi / β) ^ 2) * (laplaceConst m_γ β / (β * Real.sqrt μ)) ^ 2) ^ M :=
      hall_le.trans (pow_le_pow_left₀ (integral_nonneg fun _ => by dsimp [fFlip]; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]) hflip_le M)
    have hden_pos : 0 < ((wellLowerConst m_γ β / (β * Real.sqrt μ)) ^ 2) ^ M :=
      pow_pos (sq_pos_of_pos (div_pos (wellLowerConst_pos m_γ β) (by positivity))) M
    have hZ_low' : ((wellLowerConst m_γ β / (β * Real.sqrt μ)) ^ 2) ^ M ≤
        Real.exp (-((2 * M : ℕ) : ℝ) * μ) * latCosineZ (4 * k) κ m_γ μ β Real.pi := by
      convert hZ_low using 2; congr 1; ring
    have hdiv := div_le_div₀ (pow_nonneg (by have := laplaceConst_pos hm hβ; positivity) M) hnum_le hden_pos hZ_low'
    rwa [← div_pow, hratio_eq] at hdiv
  rw [hprob_eq]
  have hS0_le : S₀.card ≤ M := by have := Finset.card_le_univ S₀; simpa [M] using this
  have hpow_le : ((∫ φ : LatField (4 * k), E.indicator (fun _ => (1 : ℝ)) φ * latCosineWeight κ m_γ μ β Real.pi φ) /
        latCosineZ (4 * k) κ m_γ μ β Real.pi) ^ M ≤ ((dominoRatio κ m_γ β μ) ^ S₀.card) ^ M := by
    rw [div_pow]
    have h1 : (∫ φ : LatField (4 * k), E.indicator (fun _ => (1 : ℝ)) φ * latCosineWeight κ m_γ μ β Real.pi φ) ^ M /
          (latCosineZ (4 * k) κ m_γ μ β Real.pi) ^ M ≤
        (I_all_dom / latCosineZ (4 * k) κ m_γ μ β Real.pi) ^ S₀.card := by
      have hdiv := div_le_div_of_nonneg_right hcb (pow_pos hZ M).le
      refine hdiv.trans_eq ?_
      have hMsplit : M = S₀.card + (M - S₀.card) := by omega
      have hpowZ : (latCosineZ (4 * k) κ m_γ μ β Real.pi) ^ M =
          (latCosineZ (4 * k) κ m_γ μ β Real.pi) ^ S₀.card *
          (latCosineZ (4 * k) κ m_γ μ β Real.pi) ^ (M - S₀.card) := by
        conv_lhs => rw [hMsplit]
        rw [pow_add]
      rw [hpowZ, div_pow, mul_div_mul_right _ _ (pow_pos hZ (M - S₀.card)).ne']
    refine h1.trans ?_
    rw [← pow_mul, mul_comm S₀.card M, pow_mul]
    exact pow_le_pow_left₀ (div_nonneg (integral_nonneg fun _ =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => by dsimp [indFlip]; split_ifs <;> norm_num)
        (latCosineWeight_pos _ _ _ _ _ _).le) hZ.le) hdom_div S₀.card
  exact le_of_pow_le_pow_left₀ hM_pos.ne' (pow_nonneg (dominoRatio_pos hm hβ hμ_pos).le _) hpow_le

/-- Unit shift in the `x`-direction on `Lat2D (4 * k)` as a bijection. -/
private def shiftX1Equiv (k : ℕ) (hk : 1 ≤ k) : Lat2D (4 * k) ≃ Lat2D (4 * k) :=
  ⟨fun x => (finSuccMod x.1, x.2), fun x => (finPredMod x.1, x.2),
   fun ⟨i, j⟩ => by
     apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp [finSuccMod, finPredMod]
     by_cases hlt : i.1 + 1 < 4 * k
     · rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + 4 * k - 1 = i.1 + 4 * k by omega,
         Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
     · have : i.1 + 1 = 4 * k := by omega
       rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega,
   fun ⟨i, j⟩ => by
     apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp [finSuccMod, finPredMod]
     by_cases h0 : i.1 = 0
     · have h1 : (4 * k - 1) % (4 * k) = 4 * k - 1 := Nat.mod_eq_of_lt (by omega)
       rw [h0, zero_add, h1, show 4 * k - 1 + 1 = 4 * k by omega, Nat.mod_self]
     · have h1 : (i.1 - 1) % (4 * k) = i.1 - 1 := Nat.mod_eq_of_lt (by omega)
       rw [show i.1 + 4 * k - 1 = (i.1 - 1) + 4 * k by omega, Nat.add_mod_right,
         h1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]⟩

private lemma dualEdgeOrient_eq_zero {N : ℕ} {e : DualEdge N} (h : dualEdgeOrient e = 0) :
    e.isVert = false ∧ e.base.1.1 % 2 = 0 := by
  unfold dualEdgeOrient at h
  cases hv : e.isVert <;> simp only [hv, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h <;>
    split_ifs at h <;> first | exact ⟨rfl, ‹_›⟩ | exact absurd h (by decide)

private lemma dualEdgeOrient_eq_one {N : ℕ} {e : DualEdge N} (h : dualEdgeOrient e = 1) :
    e.isVert = false ∧ e.base.1.1 % 2 ≠ 0 := by
  unfold dualEdgeOrient at h
  cases hv : e.isVert <;> simp only [hv, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h <;>
    split_ifs at h <;> first | exact ⟨rfl, ‹_›⟩ | exact absurd h (by decide)

private lemma dualEdgeOrient_eq_two {N : ℕ} {e : DualEdge N} (h : dualEdgeOrient e = 2) :
    e.isVert = true ∧ e.base.2.1 % 2 = 0 := by
  unfold dualEdgeOrient at h
  cases hv : e.isVert <;> simp only [hv, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h <;>
    split_ifs at h <;> first | exact ⟨rfl, ‹_›⟩ | exact absurd h (by decide)

private lemma dualEdgeOrient_eq_three {N : ℕ} {e : DualEdge N} (h : dualEdgeOrient e = 3) :
    e.isVert = true ∧ e.base.2.1 % 2 ≠ 0 := by
  unfold dualEdgeOrient at h
  cases hv : e.isVert <;> simp only [hv, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h <;>
    split_ifs at h <;> first | exact ⟨rfl, ‹_›⟩ | exact absurd h (by decide)

/-- **Volume-Uniform Dual-Edge Contour Suppression at `θ = π`:**
if `dominoRatio κ m_γ β μ ≤ exp(-4 * c)` (`0 ≤ c`), then for every `k ≥ 1` and every
`Γ : Finset (DualEdge (4 * k))`,
`P.real {φ | ∀ e ∈ Γ, φ e.cellA * φ e.cellB ≤ 0} ≤ exp(-c * Γ.card)`. -/
theorem latCosine_contour_prob_le {k : ℕ} (hk : 1 ≤ k) {κ m_γ β μ c : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m_γ) (hβ : 0 < β) (hμ1 : 1 ≤ μ) (hμκ : 4 * κ / β ^ 2 ≤ μ)
    (hc : 0 ≤ c) (hdom : dominoRatio κ m_γ β μ ≤ Real.exp (-4 * c))
    (Γ : Finset (DualEdge (4 * k))) :
    (latCosineMeasure (4 * k) κ m_γ μ β Real.pi).real
        {φ : LatField (4 * k) | ∀ e ∈ Γ, φ e.cellA * φ e.cellB ≤ 0} ≤
      Real.exp (-c * (Γ.card : ℝ)) := by
  have hμ_pos : 0 < μ := by linarith
  obtain ⟨o, ho_card⟩ := exists_orient_subset Γ
  let Γ₀ := Γ.filter fun e => dualEdgeOrient e = o
  have hsub : {φ : LatField (4 * k) | ∀ e ∈ Γ, φ e.cellA * φ e.cellB ≤ 0} ⊆
      {φ : LatField (4 * k) | ∀ e ∈ Γ₀, φ e.cellA * φ e.cellB ≤ 0} :=
    fun φ hφ e he => hφ e (Finset.mem_filter.mp he).1
  have _ := isProbabilityMeasure_latCosineMeasure (4 * k) hκ hm μ β Real.pi
  have hmono : (latCosineMeasure (4 * k) κ m_γ μ β Real.pi).real
        {φ | ∀ e ∈ Γ, φ e.cellA * φ e.cellB ≤ 0} ≤
      (latCosineMeasure (4 * k) κ m_γ μ β Real.pi).real
        {φ | ∀ e ∈ Γ₀, φ e.cellA * φ e.cellB ≤ 0} :=
    MeasureTheory.measureReal_mono hsub
  have hrot_bound : (latCosineMeasure (4 * k) κ m_γ μ β Real.pi).real
        {φ | ∀ e ∈ Γ₀, φ e.cellA * φ e.cellB ≤ 0} ≤ (dominoRatio κ m_γ β μ) ^ Γ₀.card := by
    have hsym_eq : ∀ (σ : Lat2D (4 * k) ≃ Lat2D (4 * k))
        (hkin : ∀ φ : LatField (4 * k), latKinAction κ (fun x => φ (σ x)) = latKinAction κ φ)
        (S₀ : Finset (Fin (2 * k) × Fin (4 * k))) (hcard : S₀.card = Γ₀.card)
        (hbij : ∀ q ∈ S₀, ∃ e ∈ Γ₀,
          (σ (⟨2 * q.1.1, by omega⟩, q.2) = e.cellA ∧ σ (⟨2 * q.1.1 + 1, by omega⟩, q.2) = e.cellB) ∨
          (σ (⟨2 * q.1.1, by omega⟩, q.2) = e.cellB ∧ σ (⟨2 * q.1.1 + 1, by omega⟩, q.2) = e.cellA)),
        (latCosineMeasure (4 * k) κ m_γ μ β Real.pi).real {φ | ∀ e ∈ Γ₀, φ e.cellA * φ e.cellB ≤ 0} ≤
          (dominoRatio κ m_γ β μ) ^ Γ₀.card := by
      intro σ hkin S₀ hcard hbij
      let T : LatField (4 * k) → LatField (4 * k) := fun φ x => φ (σ x)
      have hmap := latCosineMeasure_map_equiv σ κ m_γ μ β Real.pi hkin
      have hT_meas : Measurable T := measurable_pi_lambda _ fun x => measurable_pi_apply (σ x)
      let E₀ : Set (LatField (4 * k)) := {ψ | ∀ q ∈ S₀,
        ψ (⟨2 * q.1.1, by omega⟩, q.2) * ψ (⟨2 * q.1.1 + 1, by omega⟩, q.2) ≤ 0}
      have hE₀_meas : MeasurableSet E₀ := by
        have heq : E₀ = ⋂ q ∈ S₀, {ψ : LatField (4 * k) |
            ψ (⟨2 * q.1.1, by omega⟩, q.2) * ψ (⟨2 * q.1.1 + 1, by omega⟩, q.2) ≤ 0} := by ext ψ; simp [E₀]
        rw [heq]; exact Finset.measurableSet_biInter S₀ fun q _ =>
          measurableSet_le ((measurable_pi_apply ((⟨2 * q.1.1, by omega⟩, q.2) : Lat2D (4 * k))).mul
            (measurable_pi_apply ((⟨2 * q.1.1 + 1, by omega⟩, q.2) : Lat2D (4 * k)))) measurable_const
      have hpre : {φ | ∀ e ∈ Γ₀, φ e.cellA * φ e.cellB ≤ 0} ⊆ T ⁻¹' E₀ := fun φ hφ q hq => by
        obtain ⟨e, he, h1 | h2⟩ := hbij q hq
        · simp only [T, h1.1, h1.2]; exact hφ e he
        · simp only [T, h2.1, h2.2]; rw [mul_comm]; exact hφ e he
      have hm1 := MeasureTheory.measureReal_mono (μ := latCosineMeasure (4 * k) κ m_γ μ β Real.pi) hpre
      have hm2 : (latCosineMeasure (4 * k) κ m_γ μ β Real.pi).real (T ⁻¹' E₀) =
          (latCosineMeasure (4 * k) κ m_γ μ β Real.pi).real E₀ := by
        simp only [Measure.real_def]; rw [← Measure.map_apply hT_meas hE₀_meas, hmap]
      rw [← hcard]; exact (hm1.trans_eq hm2).trans (latCosine_orient0_prob_le hk hκ hm hβ hμ1 hμκ S₀)
    let σSw : Lat2D (4 * k) ≃ Lat2D (4 * k) := ⟨fun x => (x.2, x.1), fun x => (x.2, x.1), fun _ => rfl, fun _ => rfl⟩
    have hkin_swap : ∀ φ : LatField (4 * k), latKinAction κ (fun x => φ (σSw x)) = latKinAction κ φ := fun φ => by
      unfold latKinAction; congr 1
      exact Fintype.sum_equiv σSw _ _ fun ⟨i, j⟩ => by dsimp [σSw]; ring
    have hkin_shift1 : ∀ φ : LatField (4 * k),
        latKinAction κ (fun x => φ (shiftX1Equiv k hk x)) = latKinAction κ φ := fun φ => by
      unfold latKinAction; congr 1
      exact Fintype.sum_equiv (shiftX1Equiv k hk) _ _ fun _ => rfl
    fin_cases o
    · let f0 : DualEdge (4 * k) → Fin (2 * k) × Fin (4 * k) := fun e => (⟨e.base.1.1 / 2, by omega⟩, e.base.2)
      refine hsym_eq (Equiv.refl _) (fun _ => rfl) (Γ₀.image f0) ?_ ?_
      · refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
        obtain ⟨hv1, hm1⟩ := dualEdgeOrient_eq_zero (Finset.mem_filter.mp he₁).2
        obtain ⟨hv2, hm2⟩ := dualEdgeOrient_eq_zero (Finset.mem_filter.mp he₂).2
        have hfst := congrArg (fun p : Fin (2 * k) × Fin (4 * k) => p.1.1) heq
        have hsnd := congrArg Prod.snd heq; dsimp [f0] at hfst hsnd
        exact DualEdge.ext (hv1.trans hv2.symm) (Prod.ext (Fin.ext (by omega)) hsnd)
      · intro q hq; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hv, hmod⟩ := dualEdgeOrient_eq_zero (Finset.mem_filter.mp he).2
        refine ⟨e, he, Or.inl ⟨?_, ?_⟩⟩
        · apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp [f0, DualEdge.cellA]; omega
        · simp only [DualEdge.cellB, hv, Bool.false_eq_true, ↓reduceIte, Equiv.refl_apply]
          apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp [f0, finSuccMod]
          rw [Nat.mod_eq_of_lt (by have := e.base.1.2; omega)]; omega
    · let f1 : DualEdge (4 * k) → Fin (2 * k) × Fin (4 * k) := fun e => (⟨e.base.1.1 / 2, by omega⟩, e.base.2)
      refine hsym_eq (shiftX1Equiv k hk) hkin_shift1 (Γ₀.image f1) ?_ ?_
      · refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
        obtain ⟨hv1, hm1⟩ := dualEdgeOrient_eq_one (Finset.mem_filter.mp he₁).2
        obtain ⟨hv2, hm2⟩ := dualEdgeOrient_eq_one (Finset.mem_filter.mp he₂).2
        have hfst := congrArg (fun p : Fin (2 * k) × Fin (4 * k) => p.1.1) heq
        have hsnd := congrArg Prod.snd heq; dsimp [f1] at hfst hsnd
        exact DualEdge.ext (hv1.trans hv2.symm) (Prod.ext (Fin.ext (by omega)) hsnd)
      · intro q hq; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hv, hmod⟩ := dualEdgeOrient_eq_one (Finset.mem_filter.mp he).2
        refine ⟨e, he, Or.inl ⟨?_, ?_⟩⟩
        · simp only [shiftX1Equiv, Equiv.coe_fn_mk, DualEdge.cellA]
          apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp [f1, finSuccMod]
          rw [Nat.mod_eq_of_lt (by have := e.base.1.2; omega)]; omega
        · simp only [shiftX1Equiv, Equiv.coe_fn_mk, DualEdge.cellB, hv, Bool.false_eq_true, ↓reduceIte]
          apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp [f1, finSuccMod]; congr 1; omega
    · let f2 : DualEdge (4 * k) → Fin (2 * k) × Fin (4 * k) := fun e => (⟨e.base.2.1 / 2, by omega⟩, e.base.1)
      refine hsym_eq σSw hkin_swap (Γ₀.image f2) ?_ ?_
      · refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
        obtain ⟨hv1, hm1⟩ := dualEdgeOrient_eq_two (Finset.mem_filter.mp he₁).2
        obtain ⟨hv2, hm2⟩ := dualEdgeOrient_eq_two (Finset.mem_filter.mp he₂).2
        have hfst := congrArg (fun p : Fin (2 * k) × Fin (4 * k) => p.1.1) heq
        have hsnd := congrArg Prod.snd heq; dsimp [f2] at hfst hsnd
        exact DualEdge.ext (hv1.trans hv2.symm) (Prod.ext hsnd (Fin.ext (by omega)))
      · intro q hq; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hv, hmod⟩ := dualEdgeOrient_eq_two (Finset.mem_filter.mp he).2
        refine ⟨e, he, Or.inl ⟨?_, ?_⟩⟩
        · simp only [σSw, Equiv.coe_fn_mk, DualEdge.cellA]
          apply Prod.ext <;> [rfl; apply Fin.ext]; dsimp [f2]; omega
        · simp only [σSw, Equiv.coe_fn_mk, DualEdge.cellB, hv, ↓reduceIte]
          apply Prod.ext <;> [rfl; apply Fin.ext]; dsimp [f2, finSuccMod]
          rw [Nat.mod_eq_of_lt (by have := e.base.2.2; omega)]; omega
    · let σ3 : Lat2D (4 * k) ≃ Lat2D (4 * k) := (shiftX1Equiv k hk).trans σSw
      have hkin3 : ∀ φ : LatField (4 * k), latKinAction κ (fun x => φ (σ3 x)) = latKinAction κ φ := fun φ =>
        (hkin_shift1 (fun y => φ (σSw y))).trans (hkin_swap φ)
      let f3 : DualEdge (4 * k) → Fin (2 * k) × Fin (4 * k) := fun e => (⟨e.base.2.1 / 2, by omega⟩, e.base.1)
      refine hsym_eq σ3 hkin3 (Γ₀.image f3) ?_ ?_
      · refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
        obtain ⟨hv1, hm1⟩ := dualEdgeOrient_eq_three (Finset.mem_filter.mp he₁).2
        obtain ⟨hv2, hm2⟩ := dualEdgeOrient_eq_three (Finset.mem_filter.mp he₂).2
        have hfst := congrArg (fun p : Fin (2 * k) × Fin (4 * k) => p.1.1) heq
        have hsnd := congrArg Prod.snd heq; dsimp [f3] at hfst hsnd
        exact DualEdge.ext (hv1.trans hv2.symm) (Prod.ext hsnd (Fin.ext (by omega)))
      · intro q hq; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hv, hmod⟩ := dualEdgeOrient_eq_three (Finset.mem_filter.mp he).2
        refine ⟨e, he, Or.inl ⟨?_, ?_⟩⟩
        · simp only [σ3, Equiv.trans_apply, shiftX1Equiv, σSw, Equiv.coe_fn_mk, DualEdge.cellA]
          apply Prod.ext <;> [rfl; apply Fin.ext]; dsimp [f3, finSuccMod]
          rw [Nat.mod_eq_of_lt (by have := e.base.2.2; omega)]; omega
        · simp only [σ3, Equiv.trans_apply, shiftX1Equiv, σSw, Equiv.coe_fn_mk, DualEdge.cellB, hv, ↓reduceIte]
          apply Prod.ext <;> [rfl; apply Fin.ext]; dsimp [f3, finSuccMod]; congr 1; omega
  calc (latCosineMeasure (4 * k) κ m_γ μ β Real.pi).real {φ | ∀ e ∈ Γ, φ e.cellA * φ e.cellB ≤ 0}
      ≤ (dominoRatio κ m_γ β μ) ^ Γ₀.card := hmono.trans hrot_bound
    _ ≤ (Real.exp (-4 * c)) ^ Γ₀.card := pow_le_pow_left₀ (dominoRatio_pos hm hβ hμ_pos).le hdom _
    _ = Real.exp ((Γ₀.card : ℝ) * (-4 * c)) := (Real.exp_nat_mul (-4 * c) Γ₀.card).symm
    _ ≤ Real.exp (-c * (Γ.card : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hcardR : (Γ.card : ℝ) ≤ 4 * (Γ₀.card : ℝ) := by exact_mod_cast ho_card
        nlinarith

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
