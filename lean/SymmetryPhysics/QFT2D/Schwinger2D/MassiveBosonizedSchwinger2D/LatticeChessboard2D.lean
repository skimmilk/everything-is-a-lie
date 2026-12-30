/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeChessboard
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeLaplaceBounds

/-!
# 2D Single-Site and Domino Chessboard Estimates at `θ = π`

Combines `abstract_chessboard_1d` and `latCosine_half_rp` with the 1D/2D Laplace, barrier, and
well bounds (`LatticeLaplaceBounds`) to establish four volume-uniform estimates on `Lat2D (4 * k)`
(`k ≥ 1`, `m_γ > 0`, `β > 0`, `κ ≥ 0`, `μ ≥ max 1 (4 * κ / β²)`):

1. **2D Single-Site Chessboard (`latCosine_chessboard_site`)** and **2D Horizontal-Domino
   Chessboard (`latCosine_chessboard_domino`).**
2. **Volume-, `κ`-, and `μ`-Independent Even Moment Bounds (`latCosine_site_even_moment_le`):**
   `∫ (φ p)^{2m} ∂P ≤ (4 / m_γ²)^m * m! * (laplaceConst (m_γ / √2) β / wellLowerConst m_γ β)`.
3. **Barrier Probability Bound (`latCosine_barrier_prob_le`):**
   `P.real {φ | |φ p| ≤ π / (2 β)} ≤ (π / wellLowerConst m_γ β) * √μ * exp(-μ)`.
4. **General Dual-Edge Contour Suppression (`latCosine_contour_prob_le`):** for every dual-edge
   set `Γ : Finset (DualEdge (4 * k))`,
   `P.real {φ | ∀ e ∈ Γ, φ e.cellA * φ e.cellB ≤ 0} ≤ (dominoRatio κ m_γ β μ) ^ ((Γ.card : ℝ) / 4)`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 1. Coordinate Swap and Column/Domino Shift Invariance of `latCosineWeight` -/

private def latSwapEquiv (N : ℕ) : Lat2D N ≃ Lat2D N where
  toFun := fun x => (x.2, x.1)
  invFun := fun x => (x.2, x.1)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private lemma latCosineWeight_swap {N : ℕ} (κ m_γ μ β θ : ℝ) (φ : LatField N) :
    latCosineWeight κ m_γ μ β θ (fun x => φ (x.2, x.1)) = latCosineWeight κ m_γ μ β θ φ := by
  unfold latCosineWeight latCosineAction latKinAction
  congr 1; congr 1; congr 1
  · congr 1
    exact Fintype.sum_equiv (latSwapEquiv N) _ _ fun ⟨i, j⟩ => by dsimp [latSwapEquiv]; ring
  · exact Fintype.sum_equiv (latSwapEquiv N) _ _ fun _ => rfl

private def latShiftXEquiv {N : ℕ} (hN : 0 < N) (k : ℕ) : Lat2D N ≃ Lat2D N where
  toFun := fun x => (finShift hN k x.1, x.2)
  invFun := fun x => (finShift hN (N - k % N) x.1, x.2)
  left_inv := fun ⟨i, j⟩ => by
    apply Prod.ext <;> [apply Fin.ext; rfl]
    dsimp [finShift]
    have hk : k % N < N := Nat.mod_lt k hN
    have hdiv := Nat.div_add_mod k N
    have hsub : k % N + (N - k % N) = N := by omega
    have heq : i.1 + k + (N - k % N) = i.1 + (k / N + 1) * N := by linarith
    rw [Nat.add_mod ((i.1 + k) % N), Nat.mod_mod, ← Nat.add_mod, heq,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
  right_inv := fun ⟨i, j⟩ => by
    apply Prod.ext <;> [apply Fin.ext; rfl]
    dsimp [finShift]
    have hk : k % N < N := Nat.mod_lt k hN
    have hdiv := Nat.div_add_mod k N
    have hsub : k % N + (N - k % N) = N := by omega
    have heq : i.1 + (N - k % N) + k = i.1 + (k / N + 1) * N := by linarith
    rw [Nat.add_mod ((i.1 + (N - k % N)) % N), Nat.mod_mod, ← Nat.add_mod, heq,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]

private lemma latCosineWeight_shiftX {N : ℕ} (hN : 0 < N) (k : ℕ) (κ m_γ μ β θ : ℝ) (φ : LatField N) :
    latCosineWeight κ m_γ μ β θ (fun x => φ (finShift hN k x.1, x.2)) = latCosineWeight κ m_γ μ β θ φ := by
  unfold latCosineWeight latCosineAction latKinAction
  congr 1; congr 1; congr 1
  · congr 1
    refine Fintype.sum_equiv (latShiftXEquiv hN k) _ _ fun ⟨i, j⟩ => ?_
    have hs : finShift hN k (finSuccMod i) = finSuccMod (finShift hN k i) := by
      apply Fin.ext; dsimp [finShift, finSuccMod]
      rw [Nat.add_mod ((i.1 + 1) % N), Nat.mod_mod, ← Nat.add_mod]
      conv_rhs => rw [Nat.add_mod ((i.1 + k) % N), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    dsimp [latShiftXEquiv]; rw [hs]
  · exact Fintype.sum_equiv (latShiftXEquiv hN k) _ _ fun _ => rfl

/-- Integral change-of-variables under any site bijection preserving `latCosineWeight`. -/
private lemma integral_lat_equiv {N : ℕ} (e : Lat2D N ≃ Lat2D N) (G : LatField N → ℝ) :
    ∫ φ : LatField N, G (fun x => φ (e x)) = ∫ φ : LatField N, G φ := by
  let E : LatField N ≃ᵐ LatField N := (MeasurableEquiv.piCongrLeft (fun _ : Lat2D N => ℝ) e).symm
  have hmp : MeasurePreserving E volume volume := (MeasureTheory.volume_measurePreserving_piCongrLeft _ e).symm
  exact hmp.integral_comp' (f := E) (g := G)

/-! ### 2. 1D Column Chessboard and 2D Single-Site / Domino Chessboard Inequalities -/

/-- Bounded measurable column-observable bundle on `Lat2D (2 * h)`. -/
private structure ColObs (h : ℕ) where
  fn : (Fin (2 * h) → ℝ) → ℝ
  meas : Measurable fn
  nn : ∀ v, 0 ≤ fn v
  bd : ∃ C, ∀ v, fn v ≤ C

/-- **1D Column Chessboard Inequality on `Lat2D (2 * h)` (`h ≥ 1`):**
for any family of bounded nonnegative measurable column observables `F : Fin (2 * h) → (Fin (2 * h) → ℝ) → ℝ`,
`(∫ φ, (∏ i, F i (col i φ)) * W(φ))^(2 * h) ≤ ∏ a, ∫ φ, (∏ i, F a (col i φ)) * W(φ)`. -/
theorem latCosine_col_chessboard {h : ℕ} (hh : 1 ≤ h) {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (μ β θ : ℝ) (F : Fin (2 * h) → (Fin (2 * h) → ℝ) → ℝ)
    (hF_meas : ∀ i, Measurable (F i)) (hF_nn : ∀ i v, 0 ≤ F i v)
    (hF_bd : ∀ i, ∃ C, ∀ v, F i v ≤ C) :
    (∫ φ : LatField (2 * h), (∏ i : Fin (2 * h), F i (fun j => φ (i, j))) * latCosineWeight κ m_γ μ β θ φ) ^ (2 * h) ≤
      ∏ a : Fin (2 * h), ∫ φ : LatField (2 * h),
        (∏ i : Fin (2 * h), F a (fun j => φ (i, j))) * latCosineWeight κ m_γ μ β θ φ := by
  have hM : 0 < 2 * h := by omega
  let Φ : (Fin (2 * h) → ColObs h) → ℝ := fun G =>
    ∫ φ : LatField (2 * h), (∏ i : Fin (2 * h), (G i).fn (fun j => φ (i, j))) * latCosineWeight κ m_γ μ β θ φ
  have hnn : ∀ G, 0 ≤ Φ G := fun G => integral_nonneg fun φ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => (G i).nn _) (latCosineWeight_pos _ _ _ _ _ _).le
  have hshift : ∀ G, Φ (fun i => G (finSuccMod i)) = Φ G := fun G => by
    dsimp only [Φ]
    have hint := integral_lat_equiv (latShiftXEquiv hM (2 * h - 1))
      (fun φ => (∏ i : Fin (2 * h), (G i).fn (fun j => φ (i, j))) * latCosineWeight κ m_γ μ β θ φ)
    rw [← hint]; refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    have hwt := latCosineWeight_shiftX hM (2 * h - 1) κ m_γ μ β θ φ
    simp only [latShiftXEquiv, Equiv.coe_fn_mk] at hwt ⊢
    rw [hwt]; congr 1
    let e : Fin (2 * h) ≃ Fin (2 * h) :=
      { toFun := finSuccMod
        invFun := finPredMod
        left_inv := fun i => by
          apply Fin.ext; dsimp only [finSuccMod, finPredMod]
          by_cases hlt : i.1 + 1 < 2 * h
          · rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + 2 * h - 1 = i.1 + 2 * h by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          · have : i.1 + 1 = 2 * h := by omega
            rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        right_inv := fun i => by
          apply Fin.ext; dsimp only [finSuccMod, finPredMod]
          by_cases h0 : i.1 = 0
          · rw [h0, zero_add, show (2 * h - 1) % (2 * h) = 2 * h - 1 from Nat.mod_eq_of_lt (by omega),
              show 2 * h - 1 + 1 = 2 * h by omega, Nat.mod_self]
          · rw [show i.1 + 2 * h - 1 = (i.1 - 1) + 2 * h by omega, Nat.add_mod_right,
              show (i.1 - 1) % (2 * h) = i.1 - 1 from Nat.mod_eq_of_lt (by omega),
              show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2] }
    exact Fintype.prod_equiv e _ _ fun i => by
      congr 1; funext j; congr 1; apply Prod.ext <;> [apply Fin.ext; rfl]
      simp only [e, Equiv.coe_fn_mk, finSuccMod, finShift]
      by_cases hlt : i.1 + 1 < 2 * h
      · rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + (2 * h - 1) = i.1 + 2 * h by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      · have hi : i.1 + 1 = 2 * h := by omega
        rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hRP : ∀ G, (Φ G) ^ 2 ≤ Φ (halfReflectLeft G) * Φ (halfReflectRight G) := fun G => by
    let FL : (LatHalfIdx h → ℝ) → ℝ := fun ψ =>
      ∏ i : Fin h, (G ⟨i.1, by omega⟩).fn (fun j => ψ ⟨(⟨i.1, by omega⟩, j), i.2⟩)
    let FR : (LatHalfIdx h → ℝ) → ℝ := fun ψ =>
      ∏ i : Fin h, (G ⟨2 * h - 1 - i.1, by omega⟩).fn (fun j => ψ ⟨(⟨i.1, by omega⟩, j), i.2⟩)
    have hFL_m : Measurable FL := Finset.measurable_prod _ fun i _ =>
      (G ⟨i.1, by omega⟩).meas.comp (measurable_pi_lambda _ fun j => measurable_pi_apply _)
    have hFR_m : Measurable FR := Finset.measurable_prod _ fun i _ =>
      (G ⟨2 * h - 1 - i.1, by omega⟩).meas.comp (measurable_pi_lambda _ fun j => measurable_pi_apply _)
    have hFL_nn : ∀ ψ, 0 ≤ FL ψ := fun _ => Finset.prod_nonneg fun i _ => (G _).nn _
    have hFR_nn : ∀ ψ, 0 ≤ FR ψ := fun _ => Finset.prod_nonneg fun i _ => (G _).nn _
    have hFL_bd : ∃ C, ∀ ψ, FL ψ ≤ C := by
      choose C hC using fun i : Fin h => (G ⟨i.1, by omega⟩).bd
      exact ⟨∏ i : Fin h, C i, fun ψ => Finset.prod_le_prod (fun i _ => (G _).nn _) (fun i _ => hC i _)⟩
    have hFR_bd : ∃ C, ∀ ψ, FR ψ ≤ C := by
      choose C hC using fun i : Fin h => (G ⟨2 * h - 1 - i.1, by omega⟩).bd
      exact ⟨∏ i : Fin h, C i, fun ψ => Finset.prod_le_prod (fun i _ => (G _).nn _) (fun i _ => hC i _)⟩
    have hsplit : ∀ (H : Fin (2 * h) → ColObs h) (φ : LatField (2 * h)),
        (∏ i : Fin (2 * h), (H i).fn (fun j => φ (i, j))) =
        (∏ i : Fin h, (H ⟨i.1, by omega⟩).fn (fun j => leftHalfField φ ⟨(⟨i.1, by omega⟩, j), i.2⟩)) *
        (∏ i : Fin h, (H ⟨2 * h - 1 - i.1, by omega⟩).fn (fun j => mirRightHalfField φ ⟨(⟨i.1, by omega⟩, j), i.2⟩)) := by
      intro H φ
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (2 * h) => i.1 < h)]
      congr 1
      · refine (Finset.prod_bij (fun (i : Fin h) _ => (⟨i.1, by omega⟩ : Fin (2 * h)))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun i₁ _ i₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun k hk => ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)).symm
      · refine (Finset.prod_bij (fun (i : Fin h) _ => (⟨2 * h - 1 - i.1, by omega⟩ : Fin (2 * h)))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun i₁ _ i₂ _ heq => by have := congrArg Fin.val heq; dsimp at this; have := i₁.2; have := i₂.2; apply Fin.ext; omega)
          (fun k hk => by
            have hk2 := k.2; have hge := (Finset.mem_filter.mp hk).2
            exact ⟨⟨2 * h - 1 - k.1, by omega⟩, Finset.mem_univ _, by apply Fin.ext; dsimp; omega⟩)
          (fun i _ => by rfl)).symm
    have h1 : Φ G = ∫ φ : LatField (2 * h), FL (leftHalfField φ) * FR (mirRightHalfField φ) * latCosineWeight κ m_γ μ β θ φ :=
      integral_congr_ae (Eventually.of_forall fun φ => by dsimp only; rw [hsplit G φ])
    have h2 : Φ (halfReflectLeft G) = ∫ φ : LatField (2 * h), FL (leftHalfField φ) * FL (mirRightHalfField φ) * latCosineWeight κ m_γ μ β θ φ :=
      integral_congr_ae (Eventually.of_forall fun φ => by
        dsimp only; rw [hsplit (halfReflectLeft G) φ]; congr 2
        · exact Finset.prod_congr rfl fun i _ => by simp [halfReflectLeft, i.2]
        · exact Finset.prod_congr rfl fun i _ => by
            have hnot : ¬ (2 * h - 1 - i.1 < h) := by omega
            have hidx : (⟨2 * h - 1 - (2 * h - 1 - i.1), by omega⟩ : Fin (2 * h)) = ⟨i.1, by omega⟩ := by
              apply Fin.ext; dsimp; omega
            simp [halfReflectLeft, hnot, hidx])
    have h3 : Φ (halfReflectRight G) = ∫ φ : LatField (2 * h), FR (leftHalfField φ) * FR (mirRightHalfField φ) * latCosineWeight κ m_γ μ β θ φ :=
      integral_congr_ae (Eventually.of_forall fun φ => by
        dsimp only; rw [hsplit (halfReflectRight G) φ]; congr 2
        · exact Finset.prod_congr rfl fun i _ => by simp [halfReflectRight, i.2]
        · exact Finset.prod_congr rfl fun i _ => by
            have hnot : ¬ (2 * h - 1 - i.1 < h) := by omega
            simp [halfReflectRight, hnot])
    rw [h1, h2, h3]
    exact latCosine_half_rp hh hκ hm μ β θ FL FR hFL_m hFR_m hFL_nn hFR_nn hFL_bd hFR_bd
  exact abstract_chessboard_1d hh Φ hnn hshift hRP fun i => ⟨F i, hF_meas i, hF_nn i, hF_bd i⟩

/-- **2D Single-Site Chessboard Inequality on `Lat2D (2 * h)` (`h ≥ 1`):**
for any bounded nonnegative measurable site functions `g : Lat2D (2 * h) → ℝ → ℝ`,
`(∫ φ, (∏ x, g x (φ x)) * W(φ))^(2 * h * (2 * h)) ≤ ∏ x, ∫ φ, (∏ y, g x (φ y)) * W(φ)`. -/
theorem latCosine_chessboard_site {h : ℕ} (hh : 1 ≤ h) {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (μ β θ : ℝ) (g : Lat2D (2 * h) → ℝ → ℝ)
    (hg_meas : ∀ x, Measurable (g x)) (hg_nn : ∀ x t, 0 ≤ g x t)
    (hg_bd : ∀ x, ∃ C, ∀ t, g x t ≤ C) :
    (∫ φ : LatField (2 * h), (∏ x : Lat2D (2 * h), g x (φ x)) * latCosineWeight κ m_γ μ β θ φ) ^ ((2 * h) * (2 * h)) ≤
      ∏ x : Lat2D (2 * h), ∫ φ : LatField (2 * h),
        (∏ y : Lat2D (2 * h), g x (φ y)) * latCosineWeight κ m_γ μ β θ φ := by
  -- Step 1: Horizontal 1D chessboard across columns `i : Fin (2 * h)`
  let F : Fin (2 * h) → (Fin (2 * h) → ℝ) → ℝ := fun i v => ∏ j : Fin (2 * h), g (i, j) (v j)
  have h1 := latCosine_col_chessboard hh hκ hm μ β θ F
    (fun i => Finset.measurable_prod _ fun j _ => (hg_meas (i, j)).comp (measurable_pi_apply j))
    (fun i v => Finset.prod_nonneg fun j _ => hg_nn (i, j) _)
    (fun i => by
      choose C hC using fun j : Fin (2 * h) => hg_bd (i, j)
      exact ⟨∏ j : Fin (2 * h), C j, fun v => Finset.prod_le_prod (fun j _ => hg_nn _ _) (fun j _ => hC j _)⟩)
  have hlhs_eq : ∫ φ : LatField (2 * h), (∏ x : Lat2D (2 * h), g x (φ x)) * latCosineWeight κ m_γ μ β θ φ =
      ∫ φ : LatField (2 * h), (∏ i : Fin (2 * h), F i (fun j => φ (i, j))) * latCosineWeight κ m_γ μ β θ φ :=
    integral_congr_ae (Eventually.of_forall fun φ => by dsimp only; rw [Fintype.prod_prod_type])
  rw [hlhs_eq, pow_mul]
  have hpow1 := pow_le_pow_left₀ (pow_nonneg (integral_nonneg fun _ =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hg_nn _ _)
      (latCosineWeight_pos _ _ _ _ _ _).le) _) h1 (2 * h)
  rw [← Finset.prod_pow] at hpow1
  refine hpow1.trans ?_
  rw [Fintype.prod_prod_type]
  refine Finset.prod_le_prod (fun a _ => pow_nonneg (integral_nonneg fun _ =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hg_nn _ _)
      (latCosineWeight_pos _ _ _ _ _ _).le) _) fun a _ => ?_
  -- Step 2: Transpose `(i, j) ↦ (j, i)` and apply horizontal 1D chessboard across rows `j : Fin (2 * h)`!
  let G : Fin (2 * h) → (Fin (2 * h) → ℝ) → ℝ := fun j u => ∏ i : Fin (2 * h), g (a, j) (u i)
  have h2 := latCosine_col_chessboard hh hκ hm μ β θ G
    (fun j => Finset.measurable_prod _ fun i _ => (hg_meas (a, j)).comp (measurable_pi_apply i))
    (fun j u => Finset.prod_nonneg fun i _ => hg_nn (a, j) _)
    (fun j => by
      obtain ⟨C, hC⟩ := hg_bd (a, j)
      have hC_nn : 0 ≤ C := (hg_nn (a, j) 0).trans (hC 0)
      exact ⟨C ^ (2 * h), fun u => (Finset.prod_le_prod (fun _ _ => hg_nn _ _) (fun _ _ => hC _)).trans_eq
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])⟩)
  have hswap_lhs : ∫ φ : LatField (2 * h), (∏ i : Fin (2 * h), F a (fun j => φ (i, j))) * latCosineWeight κ m_γ μ β θ φ =
      ∫ φ : LatField (2 * h), (∏ j : Fin (2 * h), G j (fun i => φ (j, i))) * latCosineWeight κ m_γ μ β θ φ := by
    rw [← integral_lat_equiv (latSwapEquiv (2 * h))]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    simp only [latSwapEquiv, Equiv.coe_fn_mk]; rw [latCosineWeight_swap]; congr 1
    dsimp only [F, G]; rw [Finset.prod_comm]
  have hswap_rhs : ∀ b : Fin (2 * h),
      ∫ φ : LatField (2 * h), (∏ j : Fin (2 * h), G b (fun i => φ (j, i))) * latCosineWeight κ m_γ μ β θ φ =
      ∫ φ : LatField (2 * h), (∏ y : Lat2D (2 * h), g (a, b) (φ y)) * latCosineWeight κ m_γ μ β θ φ := fun b => by
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    dsimp only [G]; rw [Fintype.prod_prod_type]
  rw [hswap_lhs]
  exact h2.trans_eq (Finset.prod_congr rfl fun b _ => hswap_rhs b)

/-- Symmetric bounded measurable horizontal-domino observable bundle on `Lat2D (4 * k)`. -/
private structure DomColObs (k : ℕ) where
  fn : (Fin (4 * k) → ℝ) → (Fin (4 * k) → ℝ) → ℝ
  meas : Measurable (fun p : (Fin (4 * k) → ℝ) × (Fin (4 * k) → ℝ) => fn p.1 p.2)
  nn : ∀ u v, 0 ≤ fn u v
  symm : ∀ u v, fn u v = fn v u
  bd : ∃ C, ∀ u v, fn u v ≤ C

/-- **2D Horizontal-Domino Chessboard Inequality on `Lat2D (4 * k)` (`k ≥ 1`):**
for any bounded nonnegative measurable symmetric domino functions `d : Fin (2 * k) × Fin (4 * k) → ℝ → ℝ → ℝ`
(`d p u v = d p v u`),
`(∫ φ, (∏ p, d p (φ (2 p.1, p.2)) (φ (2 p.1 + 1, p.2))) * W(φ))^(2 * k * (4 * k)) ≤
  ∏ p, ∫ φ, (∏ q, d p (φ (2 q.1, q.2)) (φ (2 q.1 + 1, q.2))) * W(φ)`. -/
theorem latCosine_chessboard_domino {k : ℕ} (hk : 1 ≤ k) {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (μ β θ : ℝ) (d : Fin (2 * k) × Fin (4 * k) → ℝ → ℝ → ℝ)
    (hd_meas : ∀ p, Measurable (fun q : ℝ × ℝ => d p q.1 q.2))
    (hd_nn : ∀ p u v, 0 ≤ d p u v)
    (hd_symm : ∀ p u v, d p u v = d p v u)
    (hd_bd : ∀ p, ∃ C, ∀ u v, d p u v ≤ C) :
    (∫ φ : LatField (4 * k),
        (∏ p : Fin (2 * k) × Fin (4 * k),
          d p (φ (⟨2 * p.1.1, by omega⟩, p.2)) (φ (⟨2 * p.1.1 + 1, by omega⟩, p.2))) *
        latCosineWeight κ m_γ μ β θ φ) ^ ((2 * k) * (4 * k)) ≤
      ∏ p : Fin (2 * k) × Fin (4 * k), ∫ φ : LatField (4 * k),
        (∏ q : Fin (2 * k) × Fin (4 * k),
          d p (φ (⟨2 * q.1.1, by omega⟩, q.2)) (φ (⟨2 * q.1.1 + 1, by omega⟩, q.2))) *
        latCosineWeight κ m_γ μ β θ φ := by
  have h4k : 0 < 4 * k := by omega
  have h2k : 0 < 2 * k := by omega
  -- Step 1: Horizontal 1D domino-column chessboard of length `2 * k` (using `latCosine_half_rp` at `h = 2 * k`!)
  let Φ : (Fin (2 * k) → DomColObs k) → ℝ := fun D =>
    ∫ φ : LatField (4 * k),
      (∏ a : Fin (2 * k), (D a).fn (fun j => φ (⟨2 * a.1, by omega⟩, j)) (fun j => φ (⟨2 * a.1 + 1, by omega⟩, j))) *
      latCosineWeight κ m_γ μ β θ φ
  have hnn : ∀ D, 0 ≤ Φ D := fun D => integral_nonneg fun φ =>
    mul_nonneg (Finset.prod_nonneg fun a _ => (D a).nn _ _) (latCosineWeight_pos _ _ _ _ _ _).le
  have hshift : ∀ D, Φ (fun a => D (finSuccMod a)) = Φ D := fun D => by
    dsimp only [Φ]
    have h := integral_lat_equiv (latShiftXEquiv h4k (4 * k - 2))
      (fun φ => (∏ a : Fin (2 * k), (D a).fn (fun j => φ (⟨2 * a.1, by omega⟩, j))
        (fun j => φ (⟨2 * a.1 + 1, by omega⟩, j))) * latCosineWeight κ m_γ μ β θ φ)
    rw [← h]; refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    have hwt := latCosineWeight_shiftX h4k (4 * k - 2) κ m_γ μ β θ φ
    simp only [latShiftXEquiv, Equiv.coe_fn_mk] at hwt ⊢; rw [hwt]; congr 1
    let e : Fin (2 * k) ≃ Fin (2 * k) :=
      { toFun := finSuccMod
        invFun := finPredMod
        left_inv := fun i => by
          apply Fin.ext; dsimp only [finSuccMod, finPredMod]
          by_cases hlt : i.1 + 1 < 2 * k
          · rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + 2 * k - 1 = i.1 + 2 * k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          · have : i.1 + 1 = 2 * k := by omega
            rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        right_inv := fun i => by
          apply Fin.ext; dsimp only [finSuccMod, finPredMod]
          by_cases h0 : i.1 = 0
          · rw [h0, zero_add, show (2 * k - 1) % (2 * k) = 2 * k - 1 from Nat.mod_eq_of_lt (by omega),
              show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self]
          · rw [show i.1 + 2 * k - 1 = (i.1 - 1) + 2 * k by omega, Nat.add_mod_right,
              show (i.1 - 1) % (2 * k) = i.1 - 1 from Nat.mod_eq_of_lt (by omega),
              show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2] }
    exact Fintype.prod_equiv e _ _ fun a => by
      have ha := a.2
      have h0 : finShift h4k (4 * k - 2) ⟨2 * (finSuccMod a).1, by omega⟩ = ⟨2 * a.1, by omega⟩ := by
        apply Fin.ext; dsimp only [finShift, finSuccMod]
        by_cases hlt : a.1 + 1 < 2 * k
        · rw [Nat.mod_eq_of_lt hlt, show 2 * (a.1 + 1) + (4 * k - 2) = 2 * a.1 + 4 * k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have : a.1 + 1 = 2 * k := by omega
          rw [this, Nat.mod_self, mul_zero, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      have h1 : finShift h4k (4 * k - 2) ⟨2 * (finSuccMod a).1 + 1, by omega⟩ = ⟨2 * a.1 + 1, by omega⟩ := by
        apply Fin.ext; dsimp only [finShift, finSuccMod]
        by_cases hlt : a.1 + 1 < 2 * k
        · rw [Nat.mod_eq_of_lt hlt, show 2 * (a.1 + 1) + 1 + (4 * k - 2) = (2 * a.1 + 1) + 4 * k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have : a.1 + 1 = 2 * k := by omega
          rw [this, Nat.mod_self, mul_zero, zero_add, show 1 + (4 * k - 2) = 4 * k - 1 by omega,
            Nat.mod_eq_of_lt (by omega)]; omega
      congr 1 <;> funext j <;> simp [e, h0, h1]
  have hRP : ∀ D, (Φ D) ^ 2 ≤ Φ (halfReflectLeft D) * Φ (halfReflectRight D) := fun D => by
    let e42 : Lat2D (4 * k) ≃ Lat2D (2 * (2 * k)) :=
      { toFun := fun ⟨i, j⟩ => (⟨i.1, by omega⟩, ⟨j.1, by omega⟩)
        invFun := fun ⟨i, j⟩ => (⟨i.1, by omega⟩, ⟨j.1, by omega⟩)
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    let E42 : LatField (4 * k) ≃ᵐ LatField (2 * (2 * k)) :=
      MeasurableEquiv.piCongrLeft (fun _ => ℝ) e42
    have hmp42 : MeasurePreserving E42 volume volume :=
      MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) e42
    have hwt42 : ∀ φ : LatField (2 * (2 * k)),
        latCosineWeight κ m_γ μ β θ (E42.symm φ) = latCosineWeight κ m_γ μ β θ φ := fun φ => by
      have hEval : ∀ x : Lat2D (4 * k), E42.symm φ x = φ (e42 x) := fun x => by
        simp [E42, MeasurableEquiv.piCongrLeft]
      unfold latCosineWeight latCosineAction latKinAction
      apply congrArg Real.exp; apply congrArg Neg.neg; congr 1
      · congr 1
        refine Fintype.sum_equiv e42 _ _ fun ⟨i, j⟩ => ?_
        have hs1 : e42 (finSuccMod i, j) = (finSuccMod (e42 (i, j)).1, (e42 (i, j)).2) := by
          apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp [e42, finSuccMod]; congr 1; ring
        have hs2 : e42 (i, finSuccMod j) = ((e42 (i, j)).1, finSuccMod (e42 (i, j)).2) := by
          apply Prod.ext <;> [rfl; apply Fin.ext]; dsimp [e42, finSuccMod]; congr 1; ring
        rw [hEval, hEval, hEval, hs1, hs2]
      · exact Fintype.sum_equiv e42 _ _ fun x => by rw [hEval]
    have hΦ42 : ∀ H : Fin (2 * k) → DomColObs k,
        Φ H = ∫ φ : LatField (2 * (2 * k)),
          (∏ a : Fin (2 * k), (H a).fn
            (fun j => φ (⟨2 * a.1, by omega⟩, ⟨j.1, by omega⟩))
            (fun j => φ (⟨2 * a.1 + 1, by omega⟩, ⟨j.1, by omega⟩))) *
          latCosineWeight κ m_γ μ β θ φ := fun H => by
      dsimp only [Φ]; rw [← hmp42.symm.integral_comp' (f := E42.symm)]
      refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
      have hEval : ∀ x : Lat2D (4 * k), E42.symm φ x = φ (e42 x) := fun x => by
        simp [E42, MeasurableEquiv.piCongrLeft]
      dsimp only; rw [hwt42 φ]; congr 1
    let FL : (LatHalfIdx (2 * k) → ℝ) → ℝ := fun ψ =>
      ∏ a : Fin k, (D ⟨a.1, by omega⟩).fn
        (fun j => ψ ⟨(⟨2 * a.1, by omega⟩, ⟨j.1, by omega⟩), by dsimp; omega⟩)
        (fun j => ψ ⟨(⟨2 * a.1 + 1, by omega⟩, ⟨j.1, by omega⟩), by dsimp; omega⟩)
    let FR : (LatHalfIdx (2 * k) → ℝ) → ℝ := fun ψ =>
      ∏ a : Fin k, (D ⟨2 * k - 1 - a.1, by omega⟩).fn
        (fun j => ψ ⟨(⟨2 * a.1, by omega⟩, ⟨j.1, by omega⟩), by dsimp; omega⟩)
        (fun j => ψ ⟨(⟨2 * a.1 + 1, by omega⟩, ⟨j.1, by omega⟩), by dsimp; omega⟩)
    have hFL_m : Measurable FL := Finset.measurable_prod Finset.univ fun a _ => by
      have hm1 : Measurable (fun ψ : LatHalfIdx (2 * k) → ℝ =>
          fun j : Fin (4 * k) => ψ ⟨(⟨2 * a.1, by omega⟩, ⟨j.1, by omega⟩), by dsimp; omega⟩) :=
        measurable_pi_lambda _ fun j => measurable_pi_apply _
      have hm2 : Measurable (fun ψ : LatHalfIdx (2 * k) → ℝ =>
          fun j : Fin (4 * k) => ψ ⟨(⟨2 * a.1 + 1, by omega⟩, ⟨j.1, by omega⟩), by dsimp; omega⟩) :=
        measurable_pi_lambda _ fun j => measurable_pi_apply _
      exact (D ⟨a.1, by omega⟩).meas.comp (hm1.prodMk hm2)
    have hFR_m : Measurable FR := Finset.measurable_prod Finset.univ fun a _ => by
      have hm1 : Measurable (fun ψ : LatHalfIdx (2 * k) → ℝ =>
          fun j : Fin (4 * k) => ψ ⟨(⟨2 * a.1, by omega⟩, ⟨j.1, by omega⟩), by dsimp; omega⟩) :=
        measurable_pi_lambda _ fun j => measurable_pi_apply _
      have hm2 : Measurable (fun ψ : LatHalfIdx (2 * k) → ℝ =>
          fun j : Fin (4 * k) => ψ ⟨(⟨2 * a.1 + 1, by omega⟩, ⟨j.1, by omega⟩), by dsimp; omega⟩) :=
        measurable_pi_lambda _ fun j => measurable_pi_apply _
      exact (D ⟨2 * k - 1 - a.1, by omega⟩).meas.comp (hm1.prodMk hm2)
    have hFL_nn : ∀ ψ, 0 ≤ FL ψ := fun _ => Finset.prod_nonneg fun _ _ => (D _).nn _ _
    have hFR_nn : ∀ ψ, 0 ≤ FR ψ := fun _ => Finset.prod_nonneg fun _ _ => (D _).nn _ _
    have hFL_bd : ∃ C, ∀ ψ, FL ψ ≤ C := by
      choose C hC using fun a : Fin k => (D ⟨a.1, by omega⟩).bd
      exact ⟨∏ a : Fin k, C a, fun ψ => Finset.prod_le_prod (fun _ _ => (D _).nn _ _) (fun a _ => hC a _ _)⟩
    have hFR_bd : ∃ C, ∀ ψ, FR ψ ≤ C := by
      choose C hC using fun a : Fin k => (D ⟨2 * k - 1 - a.1, by omega⟩).bd
      exact ⟨∏ a : Fin k, C a, fun ψ => Finset.prod_le_prod (fun _ _ => (D _).nn _ _) (fun a _ => hC a _ _)⟩
    have hsplit : ∀ (H : Fin (2 * k) → DomColObs k) (φ : LatField (2 * (2 * k))),
        (∏ a : Fin (2 * k), (H a).fn
          (fun j => φ (⟨2 * a.1, by omega⟩, ⟨j.1, by omega⟩))
          (fun j => φ (⟨2 * a.1 + 1, by omega⟩, ⟨j.1, by omega⟩))) =
        (∏ a : Fin k, (H ⟨a.1, by omega⟩).fn
          (fun j => leftHalfField φ ⟨(⟨2 * a.1, by omega⟩, ⟨j.1, by omega⟩), by dsimp; omega⟩)
          (fun j => leftHalfField φ ⟨(⟨2 * a.1 + 1, by omega⟩, ⟨j.1, by omega⟩), by dsimp; omega⟩)) *
        (∏ a : Fin k, (H ⟨2 * k - 1 - a.1, by omega⟩).fn
          (fun j => mirRightHalfField φ ⟨(⟨2 * a.1, by omega⟩, ⟨j.1, by omega⟩), by dsimp; omega⟩)
          (fun j => mirRightHalfField φ ⟨(⟨2 * a.1 + 1, by omega⟩, ⟨j.1, by omega⟩), by dsimp; omega⟩)) := by
      intro H φ
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : Fin (2 * k) => a.1 < k)]
      congr 1
      · refine (Finset.prod_bij (fun (a : Fin k) _ => (⟨a.1, by omega⟩ : Fin (2 * k)))
          (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
          (fun a₁ _ a₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun b hb => ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)).symm
      · refine (Finset.prod_bij (fun (a : Fin k) _ => (⟨2 * k - 1 - a.1, by omega⟩ : Fin (2 * k)))
          (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun a₁ _ a₂ _ heq => by have := congrArg Fin.val heq; dsimp at this; have := a₁.2; have := a₂.2; apply Fin.ext; omega)
          (fun b hb => by
            have hb2 := b.2; have hge := (Finset.mem_filter.mp hb).2
            exact ⟨⟨2 * k - 1 - b.1, by omega⟩, Finset.mem_univ _, by apply Fin.ext; dsimp; omega⟩)
          (fun a _ => by
            rw [(H ⟨2 * k - 1 - a.1, by omega⟩).symm]
            congr 1 <;> funext j <;> (dsimp only [mirRightHalfField]; congr 1; apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp; omega))).symm
    have hbase := latCosine_half_rp (h := 2 * k) (by omega) hκ hm μ β θ FL FR hFL_m hFR_m hFL_nn hFR_nn hFL_bd hFR_bd
    have h1 : Φ D = ∫ φ : LatField (2 * (2 * k)), FL (leftHalfField φ) * FR (mirRightHalfField φ) * latCosineWeight κ m_γ μ β θ φ := by
      rw [hΦ42 D]; exact integral_congr_ae (Eventually.of_forall fun φ => by dsimp only; rw [hsplit D φ])
    have h2 : Φ (halfReflectLeft D) = ∫ φ : LatField (2 * (2 * k)), FL (leftHalfField φ) * FL (mirRightHalfField φ) * latCosineWeight κ m_γ μ β θ φ := by
      rw [hΦ42 (halfReflectLeft D)]
      exact integral_congr_ae (Eventually.of_forall fun φ => by
        dsimp only; rw [hsplit (halfReflectLeft D) φ]; congr 2
        · exact Finset.prod_congr rfl fun a _ => by simp [halfReflectLeft, a.2]
        · exact Finset.prod_congr rfl fun a _ => by
            have hnot : ¬ (2 * k - 1 - a.1 < k) := by omega
            have hidx : (⟨2 * k - 1 - (2 * k - 1 - a.1), by omega⟩ : Fin (2 * k)) = ⟨a.1, by omega⟩ := by
              apply Fin.ext; dsimp; omega
            simp [halfReflectLeft, hnot, hidx])
    have h3 : Φ (halfReflectRight D) = ∫ φ : LatField (2 * (2 * k)), FR (leftHalfField φ) * FR (mirRightHalfField φ) * latCosineWeight κ m_γ μ β θ φ := by
      rw [hΦ42 (halfReflectRight D)]
      exact integral_congr_ae (Eventually.of_forall fun φ => by
        dsimp only; rw [hsplit (halfReflectRight D) φ]; congr 2
        · exact Finset.prod_congr rfl fun a _ => by simp [halfReflectRight, a.2]
        · exact Finset.prod_congr rfl fun a _ => by
            have hnot : ¬ (2 * k - 1 - a.1 < k) := by omega
            simp [halfReflectRight, hnot])
    rw [h1, h2, h3]; exact hbase
  let D₀ : Fin (2 * k) → DomColObs k := fun a =>
    { fn := fun u v => ∏ j : Fin (4 * k), d (a, j) (u j) (v j)
      meas := Finset.measurable_prod Finset.univ fun j _ => by
        have hm1 : Measurable (fun p : (Fin (4 * k) → ℝ) × (Fin (4 * k) → ℝ) => p.1 j) :=
          (measurable_pi_apply j).comp measurable_fst
        have hm2 : Measurable (fun p : (Fin (4 * k) → ℝ) × (Fin (4 * k) → ℝ) => p.2 j) :=
          (measurable_pi_apply j).comp measurable_snd
        exact (hd_meas (a, j)).comp (hm1.prodMk hm2)
      nn := fun u v => Finset.prod_nonneg fun j _ => hd_nn (a, j) _ _
      symm := fun u v => Finset.prod_congr rfl fun j _ => hd_symm (a, j) _ _
      bd := by
        choose C hC using fun j : Fin (4 * k) => hd_bd (a, j)
        exact ⟨∏ j : Fin (4 * k), C j, fun u v => Finset.prod_le_prod (fun j _ => hd_nn _ _ _) (fun j _ => hC j _ _)⟩ }
  have hstep1 := abstract_chessboard_1d hk Φ hnn hshift hRP D₀
  have hlhs_eq : (∫ φ : LatField (4 * k),
        (∏ p : Fin (2 * k) × Fin (4 * k),
          d p (φ (⟨2 * p.1.1, by omega⟩, p.2)) (φ (⟨2 * p.1.1 + 1, by omega⟩, p.2))) *
        latCosineWeight κ m_γ μ β θ φ) = Φ D₀ :=
    integral_congr_ae (Eventually.of_forall fun φ => by dsimp [Φ, D₀]; rw [Fintype.prod_prod_type])
  rw [hlhs_eq, pow_mul]
  have hpow1 := pow_le_pow_left₀ (pow_nonneg (hnn D₀) _) hstep1 (4 * k)
  rw [← Finset.prod_pow] at hpow1
  refine hpow1.trans ?_
  rw [Fintype.prod_prod_type]
  refine Finset.prod_le_prod (fun a _ => pow_nonneg (hnn _) _) fun a _ => ?_
  -- Step 2: Vertical 1D chessboard across rows `j : Fin (2 * (2 * k))` (transpose + `latCosine_col_chessboard` at `h = 2 * k`)!
  let e42 : Lat2D (4 * k) ≃ Lat2D (2 * (2 * k)) :=
    { toFun := fun ⟨i, j⟩ => (⟨i.1, by omega⟩, ⟨j.1, by omega⟩)
      invFun := fun ⟨i, j⟩ => (⟨i.1, by omega⟩, ⟨j.1, by omega⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  let E42 : LatField (4 * k) ≃ᵐ LatField (2 * (2 * k)) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) e42
  have hmp42 : MeasurePreserving E42 volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) e42
  have hwt42 : ∀ φ : LatField (2 * (2 * k)),
      latCosineWeight κ m_γ μ β θ (E42.symm φ) = latCosineWeight κ m_γ μ β θ φ := fun φ => by
    have hEval : ∀ x : Lat2D (4 * k), E42.symm φ x = φ (e42 x) := fun x => by
      simp [E42, MeasurableEquiv.piCongrLeft]
    unfold latCosineWeight latCosineAction latKinAction
    apply congrArg Real.exp; apply congrArg Neg.neg; congr 1
    · congr 1
      refine Fintype.sum_equiv e42 _ _ fun ⟨i, j⟩ => ?_
      have hs1 : e42 (finSuccMod i, j) = (finSuccMod (e42 (i, j)).1, (e42 (i, j)).2) := by
        apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp [e42, finSuccMod]; congr 1; ring
      have hs2 : e42 (i, finSuccMod j) = ((e42 (i, j)).1, finSuccMod (e42 (i, j)).2) := by
        apply Prod.ext <;> [rfl; apply Fin.ext]; dsimp [e42, finSuccMod]; congr 1; ring
      rw [hEval, hEval, hEval, hs1, hs2]
    · exact Fintype.sum_equiv e42 _ _ fun x => by rw [hEval]
  let G : Fin (2 * (2 * k)) → (Fin (2 * (2 * k)) → ℝ) → ℝ := fun j u =>
    ∏ b : Fin (2 * k), d (a, ⟨j.1, by omega⟩) (u ⟨2 * b.1, by omega⟩) (u ⟨2 * b.1 + 1, by omega⟩)
  have h2 := latCosine_col_chessboard (h := 2 * k) (by omega) hκ hm μ β θ G
    (fun j => Finset.measurable_prod _ fun b _ => by
      have hm1 : Measurable (fun u : Fin (2 * (2 * k)) → ℝ => u ⟨2 * b.1, by omega⟩) := measurable_pi_apply _
      have hm2 : Measurable (fun u : Fin (2 * (2 * k)) → ℝ => u ⟨2 * b.1 + 1, by omega⟩) := measurable_pi_apply _
      exact (hd_meas (a, ⟨j.1, by omega⟩)).comp (hm1.prodMk hm2))
    (fun j u => Finset.prod_nonneg fun b _ => hd_nn (a, ⟨j.1, by omega⟩) _ _)
    (fun j => by
      obtain ⟨C, hC⟩ := hd_bd (a, ⟨j.1, by omega⟩)
      have hC_nn : 0 ≤ C := (hd_nn (a, ⟨j.1, by omega⟩) 0 0).trans (hC 0 0)
      exact ⟨C ^ (2 * k), fun u => (Finset.prod_le_prod (fun _ _ => hd_nn _ _ _) (fun _ _ => hC _ _)).trans_eq
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])⟩)
  have hswap_lhs : Φ (fun _ => D₀ a) =
      ∫ φ : LatField (2 * (2 * k)), (∏ j : Fin (2 * (2 * k)), G j (fun i => φ (j, i))) *
        latCosineWeight κ m_γ μ β θ φ := by
    dsimp only [Φ, D₀]
    rw [← hmp42.symm.integral_comp' (f := E42.symm), ← integral_lat_equiv (latSwapEquiv (2 * (2 * k)))]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    have hEval : ∀ x : Lat2D (4 * k), E42.symm (fun y => φ (y.2, y.1)) x =
        φ ((e42 x).2, (e42 x).1) := fun x => by
      simp [E42, MeasurableEquiv.piCongrLeft]
    dsimp only; rw [hwt42]; simp only [latSwapEquiv, Equiv.coe_fn_mk]; rw [latCosineWeight_swap]
    congr 1; dsimp only [G]
    rw [Finset.prod_comm]
    refine (Finset.prod_bij (fun (j : Fin (4 * k)) _ => (⟨j.1, by omega⟩ : Fin (2 * (2 * k))))
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
      (fun r _ => ⟨⟨r.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => Finset.prod_congr rfl fun b _ => by
        dsimp only; rw [hEval, hEval]; rfl))
  have hswap_rhs : ∀ j : Fin (2 * (2 * k)),
      ∫ φ : LatField (2 * (2 * k)), (∏ r : Fin (2 * (2 * k)), G j (fun i => φ (r, i))) *
        latCosineWeight κ m_γ μ β θ φ =
      ∫ φ : LatField (4 * k), (∏ q : Fin (2 * k) × Fin (4 * k),
        d (a, ⟨j.1, by omega⟩) (φ (⟨2 * q.1.1, by omega⟩, q.2)) (φ (⟨2 * q.1.1 + 1, by omega⟩, q.2))) *
        latCosineWeight κ m_γ μ β θ φ := fun j => by
    symm
    rw [← hmp42.symm.integral_comp' (f := E42.symm), ← integral_lat_equiv (latSwapEquiv (2 * (2 * k)))]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    have hEval : ∀ x : Lat2D (4 * k), E42.symm (fun y => φ (y.2, y.1)) x =
        φ ((e42 x).2, (e42 x).1) := fun x => by
      simp [E42, MeasurableEquiv.piCongrLeft]
    dsimp only; rw [hwt42]; simp only [latSwapEquiv, Equiv.coe_fn_mk]; rw [latCosineWeight_swap]
    congr 1; dsimp only [G]
    rw [Fintype.prod_prod_type, Finset.prod_comm]
    refine (Finset.prod_bij (fun (r : Fin (4 * k)) _ => (⟨r.1, by omega⟩ : Fin (2 * (2 * k))))
      (fun _ _ => Finset.mem_univ _)
      (fun r₁ _ r₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
      (fun r _ => ⟨⟨r.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun r _ => Finset.prod_congr rfl fun b _ => by
        dsimp only; rw [hEval, hEval]; rfl))
  rw [hswap_lhs]
  have h2' : (∫ φ : LatField (2 * (2 * k)), (∏ j : Fin (2 * (2 * k)), G j (fun i => φ (j, i))) *
      latCosineWeight κ m_γ μ β θ φ) ^ (4 * k) ≤
      ∏ j : Fin (2 * (2 * k)), ∫ φ : LatField (2 * (2 * k)),
        (∏ r : Fin (2 * (2 * k)), G j (fun i => φ (r, i))) * latCosineWeight κ m_γ μ β θ φ := by
    rwa [show (4 * k : ℕ) = 2 * (2 * k) by omega]
  refine h2'.trans_eq ?_
  refine (Finset.prod_bij (fun (j : Fin (2 * (2 * k))) _ => (⟨j.1, by omega⟩ : Fin (4 * k)))
    (fun _ _ => Finset.mem_univ _)
    (fun j₁ _ j₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
    (fun r _ => ⟨⟨r.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun j _ => hswap_rhs j))

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
