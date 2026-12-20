/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DGaussianConditioning

/-!
# UV-Cutoff Area-Extensive Quartic+Cubic Nelson Bound on `T²_L`

Proves `torus_nelson_quartic_cubic_cutoff_le`: for every `L ≥ 1`, `m > 0`, `lam > 0`, `β : ℝ`,
UV cutoff `N : ℕ`, and bounded measurable `g` with `|g| ≤ 1` on `[0, 1]²`,
`∫⁻ exp(-(lam L² :φ_N⁴: - β L² :φ_N³:(g))) ∂torusGFFMeasure ≤ (neuExpBound m lam β)^{L²}`.

The proof combines:
1. Martingale conditioning of cell-projected periodic Wick polynomials (`torus_nelson_K_martingale`);
2. Product-Neumann upper bound at every cosine order `K` (`torus_nelson_K_bound`);
3. Pointwise `K → ∞` convergence via `tendsto_cos2D_proj_fourierBasis2D` (`cellFK_tendsto`) and
   Fatou's lemma.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

private def cellX (L N K : ℕ) (ω : GFFSample) (α : NeuIdx L K) : ℝ :=
  ∑ k ∈ box2D N, projCoeff L α k * ω k

private def cellPhiP (L N K : ℕ) (ω : GFFSample) (j : Fin L × Fin L) (x : ℝ × ℝ) : ℝ :=
  ∑ n : Fin (K + 1) × Fin (K + 1), cellX L N K ω (j, n) * cos2D (n.1.1, n.2.1) x

private def cellVarP (L : ℕ) (m : ℝ) (N K : ℕ) (j : Fin L × Fin L) (x : ℝ × ℝ) : ℝ :=
  ∑ k ∈ box2D N, (gffEig (torusMass L m) k)⁻¹ *
    (∑ n : Fin (K + 1) × Fin (K + 1), projCoeff L (j, n) k * cos2D (n.1.1, n.2.1) x) ^ 2

private def cellFK (L : ℕ) (m lam β : ℝ) (N K : ℕ) (g : ℝ × ℝ → ℝ) (ω : GFFSample) : ℝ :=
  ∑ j : Fin L × Fin L, ∫ x in unitSquare,
    (lam * wickPoly 4 (cellVarP L m N K j x) (cellPhiP L N K ω j x) -
      β * g (cellPt L j x) * wickPoly 3 (cellVarP L m N K j x) (cellPhiP L N K ω j x))

private lemma integrable_one_add_sum_abs_pow_four (ι : Type*) [Fintype ι] :
    Integrable (fun z : ι → ℝ => (1 + ∑ α : ι, |z α|) ^ 4) (stdGaussianPi ι) := by
  let ν := stdGaussianPi ι
  have h4 : ∀ α : ι, Integrable (fun z : ι → ℝ => (z α) ^ 4) ν := fun α => by
    have hmap : ν.map (fun z : ι → ℝ => z α) = gaussianReal 0 1 := by
      simpa [ν, stdGaussianPi] using (MeasureTheory.measurePreserving_eval (fun _ : ι => gaussianReal 0 1) α).map_eq
    have hi := integrable_pow_gaussianReal_all 1 4
    rw [← hmap] at hi
    exact (integrable_map_measure hi.1 (measurable_pi_apply α).aemeasurable).mp hi
  let M : ℝ := ((Fintype.card ι + 1 : ℕ) : ℝ) ^ 3
  have hdom : Integrable (fun z : ι → ℝ => M * (1 + ∑ α : ι, (z α) ^ 4)) ν :=
    ((integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ fun α _ => h4 α)).const_mul M
  have hmeas : Measurable (fun z : ι → ℝ => (1 + ∑ α : ι, |z α|) ^ 4) :=
    (measurable_const.add (Finset.measurable_sum Finset.univ fun α _ => (measurable_pi_apply α).abs)).pow_const 4
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hcs1 : ∀ (n : ℕ) (f : Fin n → ℝ), (∑ i : Fin n, f i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (f i) ^ 2 := fun n f => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h; exact h
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let u : Fin (Fintype.card ι + 1) → ℝ := Fin.cases 1 (fun i => |z (e i)|)
  have hu_sum : ∑ i : Fin (Fintype.card ι + 1), u i = 1 + ∑ α : ι, |z α| := by
    rw [Fin.sum_univ_succ]; simp only [u, Fin.cases_zero, Fin.cases_succ]; congr 1
    exact e.sum_comp (fun α => |z α|)
  have hpow4 : (∑ i : Fin (Fintype.card ι + 1), u i) ^ 4 ≤ M * ∑ i : Fin (Fintype.card ι + 1), (u i) ^ 4 := by
    have h1 := hcs1 (Fintype.card ι + 1) u
    have h2 := hcs1 (Fintype.card ι + 1) (fun i => (u i) ^ 2)
    have h1_sq := pow_le_pow_left₀ (sq_nonneg _) h1 2
    rw [← pow_mul, mul_pow] at h1_sq
    have h2' : (∑ i : Fin (Fintype.card ι + 1), (u i) ^ 2) ^ 2 ≤
        ((Fintype.card ι + 1 : ℕ) : ℝ) * ∑ i : Fin (Fintype.card ι + 1), (u i) ^ 4 := by
      simpa only [← pow_mul] using h2
    have h3 := mul_le_mul_of_nonneg_left h2' (sq_nonneg ((Fintype.card ι + 1 : ℕ) : ℝ))
    calc (∑ i, u i) ^ 4 ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) ^ 2 * (∑ i, (u i) ^ 2) ^ 2 := h1_sq
      _ ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) ^ 2 * (((Fintype.card ι + 1 : ℕ) : ℝ) * ∑ i, (u i) ^ 4) := h3
      _ = M * ∑ i, (u i) ^ 4 := by dsimp only [M]; ring
  have hu_four : ∑ i : Fin (Fintype.card ι + 1), (u i) ^ 4 = 1 + ∑ α : ι, (z α) ^ 4 := by
    rw [Fin.sum_univ_succ]; simp only [u, Fin.cases_zero, Fin.cases_succ, one_pow]; congr 1
    rw [← e.sum_comp (fun α => (z α) ^ 4)]
    exact Finset.sum_congr rfl fun i _ => by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  rwa [hu_sum, hu_four] at hpow4

private lemma torus_nelson_K_martingale {L : ℕ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    (lam β : ℝ) (N K : ℕ) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ 1) {S : Matrix (NeuIdx L K) (NeuIdx L K) ℝ}
    (hS : S * Sᵀ = neuCovMat m L K - perCovMat m L N K) (ω : GFFSample) :
    let ν := stdGaussianPi (NeuIdx L K)
    let G : (NeuIdx L K → ℝ) → ℝ := fun z => ∑ j : Fin L × Fin L,
      ∫ x in unitSquare, (lam * wickPoly 4 (neuVar m K x) (cellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x) -
        β * g (cellPt L j x) * wickPoly 3 (neuVar m K x) (cellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x))
    Integrable G ν ∧ ∫ z, G z ∂ν = cellFK L m lam β N K g ω := by
  intro ν G
  have h2m : 0 < 2 * m := by positivity
  have hnorm_int := integrable_one_add_sum_abs_pow_four (NeuIdx L K)
  have hcell_m : ∀ j : Fin L × Fin L,
      Integrable (fun z => ∫ x in unitSquare, (lam * wickPoly 4 (neuVar m K x) (cellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x) -
        β * g (cellPt L j x) * wickPoly 3 (neuVar m K x) (cellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x))) ν ∧
      ∫ z, (∫ x in unitSquare, (lam * wickPoly 4 (neuVar m K x) (cellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x) -
        β * g (cellPt L j x) * wickPoly 3 (neuVar m K x) (cellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x))) ∂ν =
      ∫ x in unitSquare, (lam * wickPoly 4 (cellVarP L m N K j x) (cellPhiP L N K ω j x) -
        β * g (cellPt L j x) * wickPoly 3 (cellVarP L m N K j x) (cellPhiP L N K ω j x)) := fun j => by
    let H : (NeuIdx L K → ℝ) → (ℝ × ℝ) → ℝ := fun z x =>
      lam * wickPoly 4 (neuVar m K x) (cellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x) -
      β * g (cellPt L j x) * wickPoly 3 (neuVar m K x) (cellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x)
    let ρ := (volume : Measure (ℝ × ℝ)).restrict unitSquare
    have hH_int : Integrable (Function.uncurry H) (ν.prod ρ) := by
      let Mphi : ℝ := ∑ n : Fin (K + 1) × Fin (K + 1), |cellX L N K ω (j, n)| * 2
      let MS : ℝ := ∑ n : Fin (K + 1) × Fin (K + 1), ∑ β' : NeuIdx L K, |S (j, n) β'| * 2
      let Mv : ℝ := 4 * gffVar (2 * m) K
      let A := max (1 + Mphi) MS
      have hA_ge1 : 1 ≤ A := le_trans (by linarith [Finset.sum_nonneg (s := Finset.univ) fun n _ => mul_nonneg (abs_nonneg (cellX L N K ω (j, n))) (by norm_num : (0 : ℝ) ≤ 2)]) (le_max_left _ _)
      let C := (|lam| * (1 + 6 * Mv + 3 * Mv ^ 2) + |β| * (1 + 3 * Mv)) * A ^ 4
      have hH_meas : Measurable (Function.uncurry H) := by
        have hY_m : Measurable (fun p : (NeuIdx L K → ℝ) × (ℝ × ℝ) =>
            cellPhiP L N K ω j p.2 + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ p.1) (j, n) * cos2D (n.1.1, n.2.1) p.2) :=
          ((continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_cos2D _)).measurable.comp measurable_snd).add
            (Finset.measurable_sum Finset.univ fun n _ =>
              ((Finset.measurable_sum Finset.univ fun β' _ => measurable_const.mul (measurable_pi_apply β')).comp measurable_fst).mul
                ((continuous_cos2D _).measurable.comp measurable_snd))
        exact (measurable_const.mul ((continuous_wickPoly_twoArg 4).measurable.comp (((continuous_neuVar m K).measurable.comp measurable_snd).prodMk hY_m))).sub
          ((measurable_const.mul (hg_meas.comp ((continuous_cellPt L j).measurable.comp measurable_snd))).mul
            ((continuous_wickPoly_twoArg 3).measurable.comp (((continuous_neuVar m K).measurable.comp measurable_snd).prodMk hY_m)))
      refine ((hnorm_int.const_mul C).comp_fst (ν := ρ)).mono' hH_meas.aestronglyMeasurable ?_
      filter_upwards [(Measure.ae_prod_iff_ae_ae (MeasurableSet.univ.prod measurableSet_unitSquare)).mpr
        (Eventually.of_forall fun _ => (ae_restrict_mem measurableSet_unitSquare).mono fun _ hx => ⟨trivial, hx⟩)] with p ⟨_, hx⟩
      rw [Real.norm_eq_abs]
      let Z := 1 + ∑ α : NeuIdx L K, |p.1 α|
      have hZ1 : 1 ≤ Z := by linarith [Finset.sum_nonneg (s := Finset.univ) fun α _ => abs_nonneg (p.1 α)]
      have hAZ1 : 1 ≤ A * Z := one_le_mul_of_one_le_of_one_le hA_ge1 hZ1
      let Y := cellPhiP L N K ω j p.2 + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ p.1) (j, n) * cos2D (n.1.1, n.2.1) p.2
      have hY_bd : |Y| ≤ A * Z := by
        have h1 : |cellPhiP L N K ω j p.2| ≤ Mphi :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_cos2D_le _ p.2) (abs_nonneg _))
        have h2 : |∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ p.1) (j, n) * cos2D (n.1.1, n.2.1) p.2| ≤ MS * ∑ α : NeuIdx L K, |p.1 α| := by
          calc _ ≤ ∑ n : Fin (K + 1) × Fin (K + 1), |(S *ᵥ p.1) (j, n) * cos2D (n.1.1, n.2.1) p.2| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ n : Fin (K + 1) × Fin (K + 1), (∑ β' : NeuIdx L K, |S (j, n) β'| * |p.1 β'|) * 2 :=
                Finset.sum_le_sum fun n _ => by
                  rw [abs_mul]; exact mul_le_mul ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β' _ => by rw [abs_mul]))
                    (abs_cos2D_le _ p.2) (abs_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
            _ ≤ ∑ n : Fin (K + 1) × Fin (K + 1), ∑ β' : NeuIdx L K, (|S (j, n) β'| * 2) * ∑ α : NeuIdx L K, |p.1 α| :=
                Finset.sum_le_sum fun n _ => by
                  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun β' _ => ?_
                  have hle : |p.1 β'| ≤ ∑ α : NeuIdx L K, |p.1 α| :=
                    Finset.single_le_sum (f := fun α : NeuIdx L K => |p.1 α|) (fun _ _ => abs_nonneg _) (Finset.mem_univ β')
                  nlinarith [abs_nonneg (S (j, n) β')]
            _ = MS * ∑ α : NeuIdx L K, |p.1 α| := by dsimp only [MS]; simp_rw [← Finset.sum_mul]
        have htri := abs_add_le (cellPhiP L N K ω j p.2) (∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ p.1) (j, n) * cos2D (n.1.1, n.2.1) p.2)
        nlinarith [le_max_left (1 + Mphi) MS, le_max_right (1 + Mphi) MS, Finset.sum_nonneg (s := Finset.univ) fun α _ => abs_nonneg (p.1 α)]
      have hMv_nn : 0 ≤ Mv := mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => inv_nonneg.mpr (gffEig_pos h2m k).le)
      have hW4 : |wickPoly 4 (neuVar m K p.2) Y| ≤ (1 + 6 * Mv + 3 * Mv ^ 2) * (A * Z) ^ 4 := by
        have h := abs_wickPoly_four_le (neuVar_nonneg hm K p.2) (neuVar_le_four_gffVar m hm K p.2) hY_bd
        nlinarith [one_le_pow₀ (n := 4) hAZ1, pow_le_pow_right₀ hAZ1 (show 2 ≤ 4 by omega)]
      have hW3 : |wickPoly 3 (neuVar m K p.2) Y| ≤ (1 + 3 * Mv) * (A * Z) ^ 4 := by
        have h := abs_wickPoly_three_le (neuVar_nonneg hm K p.2) (neuVar_le_four_gffVar m hm K p.2) hY_bd
        nlinarith [pow_le_pow_right₀ hAZ1 (show 3 ≤ 4 by omega), le_self_pow₀ hAZ1 (show 4 ≠ 0 by omega)]
      have hsub := abs_sub (lam * wickPoly 4 (neuVar m K p.2) Y) (β * g (cellPt L j p.2) * wickPoly 3 (neuVar m K p.2) Y)
      rw [abs_mul, abs_mul, abs_mul] at hsub
      have hbg : |β| * |g (cellPt L j p.2)| * |wickPoly 3 (neuVar m K p.2) Y| ≤ |β| * ((1 + 3 * Mv) * (A * Z) ^ 4) :=
        mul_le_mul (mul_le_of_le_one_right (abs_nonneg β) (hg_bd _ (cellPt_mem_unitSquare hL j hx))) hW3 (abs_nonneg _) (abs_nonneg β)
      have hl4 := mul_le_mul_of_nonneg_left hW4 (abs_nonneg lam)
      dsimp only [Function.uncurry, H, C]; rw [mul_pow] at hl4 hbg; linarith
    refine ⟨hH_int.integral_prod_left, ?_⟩
    rw [integral_integral_swap hH_int]
    refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => ?_
    let cv : NeuIdx L K → ℝ := fun α => if α.1 = j then cos2D (α.2.1.1, α.2.2.1) x else 0
    let a : NeuIdx L K → ℝ := Sᵀ *ᵥ cv
    have hY_lin : ∀ z : NeuIdx L K → ℝ, ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x =
        ∑ β' : NeuIdx L K, a β' * z β' := fun z => by
      have h1 : ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x = cv ⬝ᵥ (S *ᵥ z) := by
        simp only [dotProduct]
        rw [Fintype.sum_prod_type (f := fun α : NeuIdx L K => cv α * (S *ᵥ z) α),
          Finset.sum_eq_single j (fun j' _ hj' => by simp [cv, hj']) (fun h => absurd (Finset.mem_univ _) h)]
        exact Finset.sum_congr rfl fun n _ => by simp [cv, mul_comm]
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; simp only [dotProduct, a]
    have hvar_eq : ∑ β' : NeuIdx L K, (a β') ^ 2 = neuVar m K x - cellVarP L m N K j x := by
      have h1 : ∑ β' : NeuIdx L K, (a β') ^ 2 = cv ⬝ᵥ ((neuCovMat m L K - perCovMat m L N K) *ᵥ cv) := by
        rw [← hS, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; simp only [dotProduct, a, sq]
      rw [h1, Matrix.sub_mulVec, dotProduct_sub]; congr 1
      · rw [neuVar, neuCov_eq_cos2D]
        simp only [dotProduct, neuCovMat, Matrix.mulVec_diagonal]
        rw [Fintype.sum_prod_type (f := fun α : NeuIdx L K => cv α * ((neuEig m (α.2.1.1, α.2.2.1))⁻¹ * cv α)),
          Finset.sum_eq_single j (fun j' _ hj' => by simp [cv, hj']) (fun h => absurd (Finset.mem_univ _) h)]
        exact Finset.sum_congr rfl fun n _ => by simp [cv]; ring
      · dsimp only [cellVarP]; simp only [dotProduct, Matrix.mulVec, perCovMat, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
        calc ∑ α : NeuIdx L K, ∑ β' : NeuIdx L K, ∑ k ∈ box2D N, cv α * ((gffEig (torusMass L m) k)⁻¹ * projCoeff L α k * projCoeff L β' k * cv β')
            = ∑ α : NeuIdx L K, ∑ k ∈ box2D N, ∑ β' : NeuIdx L K, cv α * ((gffEig (torusMass L m) k)⁻¹ * projCoeff L α k * projCoeff L β' k * cv β') :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ k ∈ box2D N, ∑ α : NeuIdx L K, ∑ β' : NeuIdx L K, cv α * ((gffEig (torusMass L m) k)⁻¹ * projCoeff L α k * projCoeff L β' k * cv β') := Finset.sum_comm
          _ = ∑ k ∈ box2D N, (gffEig (torusMass L m) k)⁻¹ * (∑ n : Fin (K + 1) × Fin (K + 1), projCoeff L (j, n) k * cos2D (n.1.1, n.2.1) x) ^ 2 :=
              Finset.sum_congr rfl fun k _ => by
                have hsum_cv : ∑ α : NeuIdx L K, cv α * projCoeff L α k = ∑ n : Fin (K + 1) × Fin (K + 1), projCoeff L (j, n) k * cos2D (n.1.1, n.2.1) x := by
                  rw [Fintype.sum_prod_type, Finset.sum_eq_single j (fun j' _ hj' => by simp [cv, hj']) (fun h => absurd (Finset.mem_univ _) h)]
                  exact Finset.sum_congr rfl fun n _ => by simp [cv, mul_comm]
                rw [← hsum_cv, sq, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun α _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun β' _ => by ring
    let v₂ : ℝ≥0 := (∑ β' : NeuIdx L K, (a β') ^ 2).toNNReal
    have hv₂_coe : (v₂ : ℝ) = neuVar m K x - cellVarP L m N K j x := by
      rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _), hvar_eq]
    have hY_meas : Measurable (fun z : NeuIdx L K → ℝ => ∑ β' : NeuIdx L K, a β' * z β') :=
      Finset.measurable_sum Finset.univ fun β' _ => measurable_const.mul (measurable_pi_apply β')
    have hcont_f : Continuous (fun y : ℝ => lam * wickPoly 4 (neuVar m K x) (cellPhiP L N K ω j x + y) -
        β * g (cellPt L j x) * wickPoly 3 (neuVar m K x) (cellPhiP L N K ω j x + y)) :=
      (continuous_const.mul ((continuous_wickPoly 4 _).comp (continuous_const.add continuous_id))).sub
        (continuous_const.mul ((continuous_wickPoly 3 _).comp (continuous_const.add continuous_id)))
    dsimp only [H]; simp_rw [hY_lin]
    rw [← integral_map hY_meas.aemeasurable hcont_f.aestronglyMeasurable, stdGaussianPi_linear_map_eq a]
    have hi := integrable_pow_gaussianReal_all v₂
    have hi4 : Integrable (fun y : ℝ => lam * wickPoly 4 (neuVar m K x) (cellPhiP L N K ω j x + y)) (gaussianReal 0 v₂) := by
      rw [show (fun y : ℝ => lam * wickPoly 4 (neuVar m K x) (cellPhiP L N K ω j x + y)) = fun y =>
          lam * ((cellPhiP L N K ω j x ^ 4 - 6 * neuVar m K x * cellPhiP L N K ω j x ^ 2 + 3 * neuVar m K x ^ 2) +
            (4 * cellPhiP L N K ω j x ^ 3 - 12 * neuVar m K x * cellPhiP L N K ω j x) * y +
            (6 * cellPhiP L N K ω j x ^ 2 - 6 * neuVar m K x) * y ^ 2 + (4 * cellPhiP L N K ω j x) * y ^ 3 + y ^ 4) from funext fun _ => by rw [wickPoly_four]; ring]
      exact ((((integrable_const _).add (((hi 1).const_mul (4 * cellPhiP L N K ω j x ^ 3 - 12 * neuVar m K x * cellPhiP L N K ω j x)).congr
        (Eventually.of_forall fun _ => by simp))).add ((hi 2).const_mul _)).add ((hi 3).const_mul _)).add (hi 4) |>.const_mul lam
    have hi3 : Integrable (fun y : ℝ => β * g (cellPt L j x) * wickPoly 3 (neuVar m K x) (cellPhiP L N K ω j x + y)) (gaussianReal 0 v₂) := by
      rw [show (fun y : ℝ => β * g (cellPt L j x) * wickPoly 3 (neuVar m K x) (cellPhiP L N K ω j x + y)) = fun y =>
          (β * g (cellPt L j x)) * ((cellPhiP L N K ω j x ^ 3 - 3 * neuVar m K x * cellPhiP L N K ω j x) +
            (3 * cellPhiP L N K ω j x ^ 2 - 3 * neuVar m K x) * y + (3 * cellPhiP L N K ω j x) * y ^ 2 + y ^ 3) from funext fun _ => by rw [wickPoly_three]; ring]
      exact (((integrable_const _).add (((hi 1).const_mul (3 * cellPhiP L N K ω j x ^ 2 - 3 * neuVar m K x)).congr
        (Eventually.of_forall fun _ => by simp))).add ((hi 2).const_mul _)).add (hi 3) |>.const_mul _
    rw [integral_sub hi4 hi3, integral_const_mul, integral_const_mul,
      show neuVar m K x = cellVarP L m N K j x + (v₂ : ℝ) by linarith [hv₂_coe],
      wickPoly_four_martingale, wickPoly_three_martingale]
  refine ⟨integrable_finsetSum Finset.univ fun j _ => (hcell_m j).1, ?_⟩
  rw [integral_finsetSum Finset.univ fun j _ => (hcell_m j).1]
  exact Finset.sum_congr rfl fun j _ => (hcell_m j).2

private lemma torus_nelson_K_bound {L : ℕ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam) (β : ℝ) (N K : ℕ) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-cellFK L m lam β N K g ω)) ∂torusGFFMeasure L hL m hm ≤
      ENNReal.ofReal ((neuExpBound m lam β) ^ (L ^ 2)) := by
  have h2m : 0 < 2 * m := by positivity
  let μ₁ := torusGFFMeasure L hL m hm
  let ν := stdGaussianPi (NeuIdx L K)
  obtain ⟨S, hS⟩ := psd_exists_sqrt (periodic_le_neumann_psd hm hL N K)
  let μ₂ : Measure ((Fin L × Fin L) → GFFSample) := Measure.pi fun _ => gffMeasure (2 * m) h2m
  let W : ((Fin L × Fin L) → GFFSample) → NeuIdx L K → ℝ := fun η α => 2 * η α.1 ((α.2.1.1 : ℤ), (α.2.2.1 : ℤ))
  let Φ : (NeuIdx L K → ℝ) → ℝ := fun v => ∑ j : Fin L × Fin L,
    ∫ x in unitSquare, (lam * wickPoly 4 (neuVar m K x) (∑ n : Fin (K + 1) × Fin (K + 1), v (j, n) * cos2D (n.1.1, n.2.1) x) -
      β * g (cellPt L j x) * wickPoly 3 (neuVar m K x) (∑ n : Fin (K + 1) × Fin (K + 1), v (j, n) * cos2D (n.1.1, n.2.1) x))
  have hΦ_meas : Measurable Φ := Finset.measurable_sum Finset.univ fun j _ =>
    (continuous_cell_wick_functional hL K j lam β (continuous_neuVar m K) (fun x _ => neuVar_nonneg hm K x) hg_meas hg_bd).measurable
  have hX_meas : Measurable (cellX L N K) := measurable_pi_lambda _ fun α =>
    Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
  have hY_meas : Measurable (fun z : NeuIdx L K → ℝ => S *ᵥ z) := measurable_pi_lambda _ fun α =>
    Finset.measurable_sum Finset.univ fun β' _ => measurable_const.mul (measurable_pi_apply β')
  have hW_meas : Measurable W := measurable_pi_lambda _ fun α =>
    measurable_const.mul ((measurable_pi_apply _).comp (measurable_pi_apply α.1))
  have hΦ_W : ∀ η : (Fin L × Fin L) → GFFSample,
      Real.exp (-Φ (W η)) = ∏ j : Fin L × Fin L,
        Real.exp (-(lam * neuWick m K 4 (fun _ => 1) (η j) - β * neuWick m K 3 (g ∘ cellPt L j) (η j))) := fun η => by
    dsimp only [Φ]; rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
    refine congrArg Real.exp (Finset.sum_congr rfl fun j _ => congrArg Neg.neg ?_)
    have hphi_eq : ∀ x, ∑ n : Fin (K + 1) × Fin (K + 1), W η (j, n) * cos2D (n.1.1, n.2.1) x = phiNeu K (η j) x := fun x => by
      unfold phiNeu linMode
      refine Finset.sum_nbij (fun n : Fin (K + 1) × Fin (K + 1) => ((n.1.1 : ℤ), (n.2.1 : ℤ)))
        (fun n _ => by simp [natBox2D]; exact ⟨Nat.le_of_lt_succ n.1.isLt, Nat.le_of_lt_succ n.2.isLt⟩)
        (fun a _ b _ h => by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (Fin.ext (Int.ofNat.inj h1)) (Fin.ext (Int.ofNat.inj h2)))
        (fun k hk => by
          simp only [Finset.mem_coe, natBox2D, Finset.mem_product, Finset.mem_Icc] at hk
          exact ⟨(⟨k.1.toNat, by omega⟩, ⟨k.2.toNat, by omega⟩), Finset.mem_coe.mpr (Finset.mem_univ _),
            Prod.ext (Int.toNat_of_nonneg hk.1.1) (Int.toNat_of_nonneg hk.2.1)⟩)
        fun n _ => by simp [W]; ring
    simp_rw [hphi_eq]
    have hphi_c : Continuous (phiNeu K (η j)) := continuous_finsetSum _ fun _ _ => (continuous_const.mul (continuous_cos2D _)).mul continuous_const
    have hcw : ∀ d, Continuous (fun x => wickPoly d (neuVar m K x) (phiNeu K (η j) x)) := fun d =>
      (continuous_wickPoly_twoArg d).comp ((continuous_neuVar m K).prodMk hphi_c)
    have hi4' : IntegrableOn (fun x => lam * (wickPoly 4 (neuVar m K x) (phiNeu K (η j) x) * 1)) unitSquare volume :=
      (continuous_const.mul ((hcw 4).mul continuous_const)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hi3' : IntegrableOn (fun x => β * (wickPoly 3 (neuVar m K x) (phiNeu K (η j) x) * g (cellPt L j x))) unitSquare volume := by
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn (hcw 3).continuousOn
      refine (integrableOn_const (C := |β| * max C 0) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        (measurable_const.mul ((hcw 3).measurable.mul (hg_meas.comp (continuous_cellPt L j).measurable))).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) (hg_bd _ (cellPt_mem_unitSquare hL j hx))).trans
            ((by simpa [Real.norm_eq_abs] using hC x hx : |_| ≤ C).trans (le_max_left _ _))) (abs_nonneg β))
    unfold neuWick; rw [← integral_const_mul, ← integral_const_mul]; dsimp only [Function.comp_apply]; rw [← integral_sub hi4' hi3']
    exact setIntegral_congr_fun measurableSet_unitSquare fun _ _ => by ring
  have hG_eq : ∀ ω z, (∑ j : Fin L × Fin L,
      ∫ x in unitSquare, (lam * wickPoly 4 (neuVar m K x) (cellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x) -
        β * g (cellPt L j x) * wickPoly 3 (neuVar m K x) (cellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x))) =
      Φ (cellX L N K ω + S *ᵥ z) := fun ω z =>
    Finset.sum_congr rfl fun j _ => setIntegral_congr_fun measurableSet_unitSquare fun x _ => by
      have hs : cellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x =
          ∑ n : Fin (K + 1) × Fin (K + 1), (cellX L N K ω + S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x := by
        dsimp only [cellPhiP]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun n _ => by simp [Pi.add_apply]; ring
      rw [hs]
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (-cellFK L m lam β N K g ω)) ∂μ₁
      ≤ ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (Real.exp (-Φ (cellX L N K ω + S *ᵥ z))) ∂ν ∂μ₁ := lintegral_mono fun ω => by
        have hm := torus_nelson_K_martingale hL hm lam β N K hg_meas hg_bd hS ω
        simp_rw [← hG_eq ω]; rw [← hm.2]; exact lintegral_exp_neg_ge_of_integrable hm.1
    _ = ∫⁻ p, ENNReal.ofReal (Real.exp (-Φ (cellX L N K p.1 + S *ᵥ p.2))) ∂(μ₁.prod ν) :=
        (lintegral_prod _ (ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).measurable.comp
          (hΦ_meas.comp ((hX_meas.comp measurable_fst).add (hY_meas.comp measurable_snd))))).aemeasurable).symm
    _ = ∫⁻ v, ENNReal.ofReal (Real.exp (-Φ v)) ∂((μ₁.prod ν).map (fun p => cellX L N K p.1 + S *ᵥ p.2)) :=
        (lintegral_map (ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).measurable.comp hΦ_meas))
          ((hX_meas.comp measurable_fst).add (hY_meas.comp measurable_snd))).symm
    _ = ∫⁻ v, ENNReal.ofReal (Real.exp (-Φ v)) ∂(μ₂.map W) := by
        dsimp only [μ₁, ν]; unfold cellX; rw [gaussian_periodic_add_law_eq hm hL N K hS]
    _ = ∫⁻ η, ENNReal.ofReal (Real.exp (-Φ (W η))) ∂μ₂ :=
        lintegral_map (ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).measurable.comp hΦ_meas)) hW_meas
    _ ≤ ENNReal.ofReal ((neuExpBound m lam β) ^ (L ^ 2)) := by
        have hfact : ∀ j : Fin L × Fin L,
            Integrable (fun ω => Real.exp (-(lam * neuWick m K 4 (fun _ => 1) ω - β * neuWick m K 3 (g ∘ cellPt L j) ω))) (gffMeasure (2 * m) h2m) ∧
            ∫ ω, Real.exp (-(lam * neuWick m K 4 (fun _ => 1) ω - β * neuWick m K 3 (g ∘ cellPt L j) ω)) ∂gffMeasure (2 * m) h2m ≤ neuExpBound m lam β :=
          fun j => integrable_exp_neuQuarticCubic_uniform m hm hlam β K (hg_meas.comp (continuous_cellPt L j).measurable)
            fun x hx => hg_bd _ (cellPt_mem_unitSquare hL j hx)
        have hint_prod : Integrable (fun η : (Fin L × Fin L) → GFFSample => Real.exp (-Φ (W η))) μ₂ := by
          simp_rw [hΦ_W]; exact Integrable.fintype_prod fun j => (hfact j).1
        rw [← ofReal_integral_eq_lintegral_ofReal hint_prod (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp_rw [hΦ_W]; dsimp only [μ₂]
        rw [integral_fintype_prod_eq_prod (E := fun _ => GFFSample)
          (f := fun j ω => Real.exp (-(lam * neuWick m K 4 (fun _ => 1) ω - β * neuWick m K 3 (g ∘ cellPt L j) ω)))]
        calc ∏ j : Fin L × Fin L, ∫ ω, Real.exp (-(lam * neuWick m K 4 (fun _ => 1) ω - β * neuWick m K 3 (g ∘ cellPt L j) ω)) ∂gffMeasure (2 * m) h2m
            ≤ ∏ _j : Fin L × Fin L, neuExpBound m lam β := Finset.prod_le_prod (fun j _ => integral_nonneg fun _ => (Real.exp_pos _).le) fun j _ => (hfact j).2
          _ = (neuExpBound m lam β) ^ (L ^ 2) := by simp [Fintype.card_prod, Fintype.card_fin, sq]

private lemma cellFK_tendsto {L : ℕ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    (lam β : ℝ) (N : ℕ) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ 1) (ω : GFFSample) :
    Tendsto (fun K => cellFK L m lam β N K g ω) atTop
      (𝓝 (lam * (L : ℝ) ^ 2 * wickSmeared (torusMass L m) N 4 (fun _ => 1) ω -
        β * (L : ℝ) ^ 2 * wickSmeared (torusMass L m) N 3 g ω)) := by
  have hLm : 0 < torusMass L m := by unfold torusMass; positivity
  have hcell_lim : ∀ j : Fin L × Fin L, Tendsto (fun K =>
      ∫ x in unitSquare, (lam * wickPoly 4 (cellVarP L m N K j x) (cellPhiP L N K ω j x) -
        β * g (cellPt L j x) * wickPoly 3 (cellVarP L m N K j x) (cellPhiP L N K ω j x)))
      atTop (𝓝 (∫ x in unitSquare, (lam * wickPoly 4 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x)) -
        β * g (cellPt L j x) * wickPoly 3 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x))))) := fun j => by
    choose Bk hBk using fun (k : ℤ × ℤ) => (tendsto_cos2D_proj_fourierBasis2D L j k).1
    let Bphi : ℝ := ∑ k ∈ box2D N, |ω k| * max (Bk k) 0
    let Bvar : ℝ := ∑ k ∈ box2D N, (gffEig (torusMass L m) k)⁻¹ * (max (Bk k) 0) ^ 2
    let Cdom : ℝ := |lam| * (Bphi ^ 4 + 6 * Bvar * Bphi ^ 2 + 3 * Bvar ^ 2) + |β| * (Bphi ^ 3 + 3 * Bvar * Bphi)
    refine tendsto_integral_of_dominated_convergence (fun _ => Cdom) (fun K => ?_)
      (integrableOn_const (C := Cdom) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)) (fun K => ?_) ?_
    · have hphi_c : Continuous (cellPhiP L N K ω j) := continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_cos2D _)
      have hvar_c : Continuous (cellVarP L m N K j) := continuous_finsetSum _ fun _ _ => continuous_const.mul ((continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_cos2D _)).pow 2)
      exact ((continuous_const.mul ((continuous_wickPoly_twoArg 4).comp (hvar_c.prodMk hphi_c))).measurable.sub
        ((measurable_const.mul (hg_meas.comp (continuous_cellPt L j).measurable)).mul
          ((continuous_wickPoly_twoArg 3).comp (hvar_c.prodMk hphi_c)).measurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
      have hp_bd : |cellPhiP L N K ω j x| ≤ Bphi := by
        have hrew : cellPhiP L N K ω j x = ∑ k ∈ box2D N, ω k * ∑ n : Fin (K + 1) × Fin (K + 1), projCoeff L (j, n) k * cos2D (n.1.1, n.2.1) x := by
          dsimp only [cellPhiP, cellX]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
        rw [hrew]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hBk k K x hx).trans (le_max_left _ _)) (abs_nonneg _))
      have hv_nn : 0 ≤ cellVarP L m N K j x := Finset.sum_nonneg fun k _ => mul_nonneg (inv_nonneg.mpr (gffEig_pos hLm k).le) (sq_nonneg _)
      have hv_bd : cellVarP L m N K j x ≤ Bvar := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hBk k K x hx).trans (le_max_left _ _)) 2) (inv_nonneg.mpr (gffEig_pos hLm k).le)
      rw [Real.norm_eq_abs]
      have h4 := abs_wickPoly_four_le hv_nn hv_bd hp_bd
      have h3 := abs_wickPoly_three_le hv_nn hv_bd hp_bd
      have hsub := abs_sub (lam * wickPoly 4 (cellVarP L m N K j x) (cellPhiP L N K ω j x))
        (β * g (cellPt L j x) * wickPoly 3 (cellVarP L m N K j x) (cellPhiP L N K ω j x))
      rw [abs_mul, abs_mul, abs_mul] at hsub
      have hbg : |β| * |g (cellPt L j x)| * |wickPoly 3 (cellVarP L m N K j x) (cellPhiP L N K ω j x)| ≤ |β| * (Bphi ^ 3 + 3 * Bvar * Bphi) :=
        mul_le_mul (mul_le_of_le_one_right (abs_nonneg β) (hg_bd _ (cellPt_mem_unitSquare hL j hx))) h3 (abs_nonneg _) (abs_nonneg β)
      nlinarith [mul_le_mul_of_nonneg_left h4 (abs_nonneg lam)]
    · filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
      have hphi_t : Tendsto (fun K => cellPhiP L N K ω j x) atTop (𝓝 (gffCutoff N ω (cellPt L j x))) := by
        have hrew : ∀ K, cellPhiP L N K ω j x = ∑ k ∈ box2D N, ω k * ∑ n : Fin (K + 1) × Fin (K + 1), projCoeff L (j, n) k * cos2D (n.1.1, n.2.1) x := fun K => by
          dsimp only [cellPhiP, cellX]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
        simp_rw [hrew]; unfold gffCutoff
        refine tendsto_finsetSum (box2D N) fun k _ => ?_
        simpa [mul_comm] using ((tendsto_cos2D_proj_fourierBasis2D L j k).2 x hx).const_mul (ω k)
      have hvar_t : Tendsto (fun K => cellVarP L m N K j x) atTop (𝓝 (gffVar (torusMass L m) N)) := by
        have hgv : gffVar (torusMass L m) N = ∑ k ∈ box2D N, (gffEig (torusMass L m) k)⁻¹ * (fourierBasis2D k (cellPt L j x)) ^ 2 := by
          rw [← gffCov_self (torusMass L m) N (cellPt L j x)]; unfold gffCov
          simpa [sq, mul_assoc] using (sum_box2D_pair_cos N (fun k => (gffEig (torusMass L m) k)⁻¹)
            (fun k => by rw [gffEig_neg]) (cellPt L j x) (cellPt L j x)).symm
        rw [hgv]; unfold cellVarP
        refine tendsto_finsetSum (box2D N) fun k _ => ?_
        simpa [sq, mul_comm, mul_left_comm] using (((tendsto_cos2D_proj_fourierBasis2D L j k).2 x hx).pow 2).const_mul (gffEig (torusMass L m) k)⁻¹
      exact (((continuous_wickPoly_twoArg 4).continuousAt.tendsto.comp (hvar_t.prodMk_nhds hphi_t)).const_mul lam).sub
        (((continuous_wickPoly_twoArg 3).continuousAt.tendsto.comp (hvar_t.prodMk_nhds hphi_t)).const_mul (β * g (cellPt L j x)))
  have hsum_eq : ∑ j : Fin L × Fin L, ∫ x in unitSquare,
      (lam * wickPoly 4 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x)) -
        β * g (cellPt L j x) * wickPoly 3 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x))) =
      lam * (L : ℝ) ^ 2 * wickSmeared (torusMass L m) N 4 (fun _ => 1) ω -
        β * (L : ℝ) ^ 2 * wickSmeared (torusMass L m) N 3 g ω := by
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hc4 : Continuous (fun y : ℝ × ℝ => wickPoly 4 (gffVar (torusMass L m) N) (gffCutoff N ω y)) :=
      (continuous_wickPoly 4 _).comp (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k))
    have hc3 : Continuous (fun y : ℝ × ℝ => wickPoly 3 (gffVar (torusMass L m) N) (gffCutoff N ω y)) :=
      (continuous_wickPoly 3 _).comp (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k))
    obtain ⟨C3, hC3⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hc3.continuousOn
    have hsplit_j : ∀ j : Fin L × Fin L, ∫ x in unitSquare,
        (lam * wickPoly 4 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x)) -
          β * g (cellPt L j x) * wickPoly 3 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x))) =
        lam * (∫ x in unitSquare, wickPoly 4 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x))) -
        β * (∫ x in unitSquare, wickPoly 3 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x)) * g (cellPt L j x)) := fun j => by
      have hi4 : IntegrableOn (fun x => lam * wickPoly 4 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x))) unitSquare volume :=
        (continuous_const.mul (hc4.comp (continuous_cellPt L j))).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hi3 : IntegrableOn (fun x => β * g (cellPt L j x) * wickPoly 3 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x))) unitSquare volume :=
        (integrableOn_const (C := |β| * max C3 0) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          ((measurable_const.mul (hg_meas.comp (continuous_cellPt L j).measurable)).mul (hc3.comp (continuous_cellPt L j)).measurable).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg β) (hg_bd _ (cellPt_mem_unitSquare hL j hx)))
              ((by simpa [Real.norm_eq_abs] using hC3 _ (cellPt_mem_unitSquare hL j hx) : |_| ≤ C3).trans (le_max_left _ _)) (abs_nonneg _) (abs_nonneg β))
      rw [integral_sub hi4 hi3, integral_const_mul,
        show (fun x => β * g (cellPt L j x) * wickPoly 3 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x))) =
          fun x => β * (wickPoly 3 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x)) * g (cellPt L j x)) from funext fun _ => by ring,
        integral_const_mul]
    simp_rw [hsplit_j, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h4eq : ∑ j : Fin L × Fin L, ∫ x in unitSquare, wickPoly 4 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x)) =
        (L : ℝ) ^ 2 * wickSmeared (torusMass L m) N 4 (fun _ => 1) ω := by
      have h := integral_unitSquare_eq_sum_cells hL hc4
      unfold wickSmeared; simp only [mul_one]; rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hLpos.ne'), one_mul]
    have h3eq : ∑ j : Fin L × Fin L, ∫ x in unitSquare, wickPoly 3 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x)) * g (cellPt L j x) =
        (L : ℝ) ^ 2 * wickSmeared (torusMass L m) N 3 g ω := by
      have h := integral_unitSquare_eq_sum_cells_meas hL (h := fun y => wickPoly 3 (gffVar (torusMass L m) N) (gffCutoff N ω y) * g y)
        (hc3.measurable.mul hg_meas) (le_max_right C3 0) fun y hy => by
          rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hg_bd y hy)).trans
            ((by simpa [Real.norm_eq_abs] using hC3 y hy : |_| ≤ C3).trans (le_max_left _ _))
      unfold wickSmeared; rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hLpos.ne'), one_mul]
    rw [h4eq, h3eq]; ring
  rw [← hsum_eq]; exact tendsto_finsetSum Finset.univ fun j _ => hcell_lim j

private lemma measurable_cellFK {L : ℕ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    (lam β : ℝ) (N K : ℕ) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ 1) :
    Measurable (cellFK L m lam β N K g) := by
  have hLm : 0 < torusMass L m := by unfold torusMass; positivity
  have hX_c : Continuous (cellX L N K) :=
    continuous_pi fun α => continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)
  unfold cellFK
  refine Finset.measurable_sum Finset.univ fun j _ => ?_
  have hvar_c : Continuous (cellVarP L m N K j) :=
    continuous_finsetSum _ fun _ _ => continuous_const.mul ((continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_cos2D _)).pow 2)
  have hvar_nn : ∀ x ∈ unitSquare, 0 ≤ cellVarP L m N K j x := fun x _ =>
    Finset.sum_nonneg fun k _ => mul_nonneg (inv_nonneg.mpr (gffEig_pos hLm k).le) (sq_nonneg _)
  have hfc := (continuous_cell_wick_functional hL K j lam β hvar_c hvar_nn hg_meas hg_bd).comp hX_c
  exact hfc.measurable

/-- **Area-Extensive Quartic+Cubic Nelson Bound at UV Cutoff `N` on `T²_L`.** -/
theorem torus_nelson_quartic_cubic_cutoff_le {L : ℕ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam) (β : ℝ) (N : ℕ) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(lam * (L : ℝ) ^ 2 * wickSmeared (torusMass L m) N 4 (fun _ => 1) ω -
        β * (L : ℝ) ^ 2 * wickSmeared (torusMass L m) N 3 g ω))) ∂torusGFFMeasure L hL m hm ≤
      ENNReal.ofReal ((neuExpBound m lam β) ^ (L ^ 2)) := by
  have hFK_meas : ∀ K, Measurable (fun ω => ENNReal.ofReal (Real.exp (-cellFK L m lam β N K g ω))) := fun K =>
    ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).measurable.comp
      (measurable_cellFK hL hm lam β N K hg_meas hg_bd))
  have hlim_eq : ∀ ω, ENNReal.ofReal (Real.exp (-(lam * (L : ℝ) ^ 2 * wickSmeared (torusMass L m) N 4 (fun _ => 1) ω -
      β * (L : ℝ) ^ 2 * wickSmeared (torusMass L m) N 3 g ω))) =
      liminf (fun K => ENNReal.ofReal (Real.exp (-cellFK L m lam β N K g ω))) atTop := fun ω =>
    (((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt.tendsto.comp
      (cellFK_tendsto hL hm lam β N hg_meas hg_bd ω)).liminf_eq).symm
  simp_rw [hlim_eq]
  exact (lintegral_liminf_le hFK_meas).trans (liminf_le_of_frequently_le' (Frequently.of_forall fun K =>
    torus_nelson_K_bound hL hm hlam β N K hg_meas hg_bd))

end

end EverythingIsALie.Bridge.Phi42D
