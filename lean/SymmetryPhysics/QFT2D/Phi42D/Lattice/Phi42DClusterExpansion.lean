/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.Phi42DClusterHilbert
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.MassGapSpectralBridge

/-!
# 2D Lattice Large-Bare-Mass `φ⁴` Mass Gap, Conditional Continuum Bridge, and Concrete Witness

Completes the 2D ferromagnetic lattice `φ⁴` cluster-decay and spectral mass-gap suite in the
explicit lattice large-bare-mass / small-hopping regime `IsSmallHopping2D a lam β` (`0 < a`,
`0 < lam`, `0 ≤ β`, `4 * β < a`, valid for arbitrary quartic coupling `lam > 0`):

1. **Conditional Continuum `ℝ²` OS Mass-Gap Bridge (`phi4R2_mass_gap_of_conditional_exp_decay`):**
   conditional on continuum connected exponential decay `hdecay` for `phi4R2OSBilinFun`, connects
   directly to `Phi4R2OSHilbert` via `MassGapSpectralBridge`, yielding spectral mass gap
   `‖T_t u‖ ≤ exp (-μ * t) * ‖u‖` on `(ℝ ∙ Ω)ᗮ` and unique vacuum `T_t u = u ↔ u ∈ ℝ ∙ Ω`.
   (Note: the lattice bare-mass condition `4 * β < a` does not survive the 2D Wick-renormalized
   continuum scaling limit `ε → 0` for fixed `lam > 0`, where `a = 2 + ε² (m² / 2 - 6 lam C_ε)`
   with `C_ε ~ log(1 / ε) / (2 π)`, so the continuum bridge remains explicitly conditional on
   continuum exponential clustering.)
2. **Strong-Coupling / Broken-Phase Contrast (`large_hopping_not_smallHopping2D`):**
   records explicitly that both the negative-mass / double-well regime (`a ≤ 0`) and the
   large-hopping regime (`a ≤ 4 * β`) lie outside `IsSmallHopping2D`.
3. **Strict Positivity on Connected Lattice Boxes & Infinite Volume
   (`phi4_2d_corr_pos_of_box`, `phi4LatSchwinger_two_pos`):**
   proves `0 < ⟨x_i x_j⟩_{latticeBox N}` and `0 < S^∞(δ_i + δ_j)` for `β > 0` by expanding the
   ferromagnetic bond factor along an explicit lattice Manhattan path.
4. **Concrete Non-Vacuous Benchmark Witness (`phi4_2d_lattice_small_hopping_witness_a1_lam1_beta18`):**
   at `a = 1`, `lam = 1`, `β = 1 / 8`, verifies `4 * β / a = 1 / 2`, explicit lattice mass gap
   `μ = Real.log 2 > 0`, `β * σ₂(1, 1) < 1 / 8`, uniform decay
   `0 ≤ ⟨x_0 x_k⟩_Λ ≤ (1 / 2) ^ ‖k‖₁` across all finite subsets `Λ`, strict positivity
   `0 < ⟨x_0 x_k⟩_{latticeBox N} ≤ 1 * (1 / 2) ^ ‖k‖₁` on every connected box containing `0, k`,
   infinite-volume strict positivity + decay, and lattice transfer-operator mass gap + unique vacuum.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Continuum `ℝ²` OS Mass-Gap Bridge & Strong-Coupling Contrast -/

/-- Conditional bridge to the continuum `ℝ²` `φ⁴₂` OS Hilbert space (`MassGapSpectralBridge`):
given continuum connected exponential decay `hdecay` with rate `μ > 0`, yields spectral mass gap
`μ` and unique vacuum on `Phi4R2OSHilbert`. -/
theorem phi4R2_mass_gap_of_conditional_exp_decay
    (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) {μ : ℝ} (hμ : 0 < μ)
    (hdecay : ∀ P : PosPolyR2, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
      |phi4R2OSBilinFun m hm lam hlam P (posPolyTimeShift t ht P) -
        (phi4R2VacuumExp m hm lam hlam P) ^ 2| ≤ C * Real.exp (-μ * t)) :
    (∀ (t : ℝ) (ht : 0 ≤ t) (u : Phi4R2OSHilbert m hm lam hlam),
      u ∈ (ℝ ∙ phi4R2OSVacuum m hm lam hlam)ᗮ →
      ‖phi4R2TransferCLM m hm lam hlam t ht u‖ ≤ Real.exp (-μ * t) * ‖u‖) ∧
    (∀ (t : ℝ) (ht : 0 < t) (u : Phi4R2OSHilbert m hm lam hlam),
      phi4R2TransferCLM m hm lam hlam t ht.le u = u ↔ u ∈ ℝ ∙ phi4R2OSVacuum m hm lam hlam) :=
  let hgap := phi4R2TransferCLM_gap_of_connected_decay m hm lam hlam hμ hdecay
  ⟨hgap, fun _ ht u => phi4R2TransferCLM_fixed_iff_vacuum_of_gap m hm lam hlam hμ hgap ht u⟩

/-- **Strong-Coupling / Broken-Phase Contrast:**
the small-hopping hypothesis `IsSmallHopping2D a lam β` (`4 * β < a`) explicitly excludes both the
double-well / negative-mass regime (`a ≤ 0`) and the large-coupling regime (`a ≤ 4 * β`), matching
the physical spontaneous `ℤ₂` symmetry-breaking phase of 2D `φ⁴`. -/
theorem large_hopping_not_smallHopping2D (a lam β : ℝ) (hstrong : a ≤ 0 ∨ a ≤ 4 * β) :
    ¬ IsSmallHopping2D a lam β := by
  rintro ⟨ha, _, _, hlt⟩; rcases hstrong with h0 | hb <;> linarith

/-! ### 2. Strict Positivity of Finite-Box & Infinite-Volume 2-Point Correlations -/

private lemma ferroUnnormExpect_ge_term {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] {J : ι → ι → ℝ} (heven : ∀ i, Measure.map Neg.neg (ν i) = ν i)
    (hJ : ∀ i j, 0 ≤ J i j) (hν : FerroIntegrable ν J) (α : ι → ℕ) (n : ℕ) :
    (n.factorial : ℝ)⁻¹ * ∫ x, monomial α x * (pairEnergy J x) ^ n ∂Measure.pi ν ≤
      ferroUnnormExpect ν J (monomial α) := by
  let g : ℕ → (ι → ℝ) → ℝ := fun M x => monomial α x * ∑ k ∈ Finset.range M, (pairEnergy J x) ^ k / (k.factorial : ℝ)
  let bound : (ι → ℝ) → ℝ := fun x => |monomial α x| * Real.exp (∑ i : ι, couplingRowSum J i * (x i) ^ 2)
  have hlim : Tendsto (fun M => ∫ x, g M x ∂Measure.pi ν) atTop (nhds (ferroUnnormExpect ν J (monomial α))) := by
    refine tendsto_integral_of_dominated_convergence bound (fun M => ?_)
      (integrable_monomial_mul_exp_rowSum hν α) (fun M => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => (tendsto_sum_range_div_factorial_exp (pairEnergy J x)).const_mul _)
    · exact ((continuous_monomial α).mul (continuous_finsetSum _ fun k _ =>
        ((continuous_pairEnergy J).pow k).div_const _)).aestronglyMeasurable
    · dsimp only [g, bound]; rw [Real.norm_eq_abs, abs_mul]
      have h1 : |∑ k ∈ Finset.range M, (pairEnergy J x) ^ k / (k.factorial : ℝ)| ≤ Real.exp |pairEnergy J x| :=
        ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ => by
          rw [abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.factorial)])).trans
          (Real.sum_le_exp_of_nonneg (abs_nonneg _) M)
      exact mul_le_mul_of_nonneg_left (h1.trans (Real.exp_le_exp.mpr (abs_pairEnergy_le J x))) (abs_nonneg _)
  have hint_k : ∀ k : ℕ, Integrable (fun x => (k.factorial : ℝ)⁻¹ * (monomial α x * (pairEnergy J x) ^ k)) (Measure.pi ν) :=
    fun k => (integrable_monomial_mul_pairEnergy_pow hν α k).const_mul _
  refine ge_of_tendsto hlim ((eventually_ge_atTop (n + 1)).mono fun M hM => ?_)
  have hrew : (fun x => g M x) = fun x => ∑ k ∈ Finset.range M, (k.factorial : ℝ)⁻¹ * (monomial α x * (pairEnergy J x) ^ k) :=
    funext fun x => by dsimp only [g]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hrew, integral_finsetSum _ fun k _ => hint_k k]
  have hle := Finset.single_le_sum
    (f := fun k => ∫ x, (k.factorial : ℝ)⁻¹ * (monomial α x * (pairEnergy J x) ^ k) ∂Measure.pi ν)
    (fun k _ => by
      rw [integral_const_mul]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (integral_monomial_mul_pairEnergy_pow_nonneg heven hJ hν k α))
    (Finset.mem_range.mpr (by omega : n < M))
  rwa [integral_const_mul] at hle

private lemma integral_two_mul_pairEnergy_pow_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ℝ) {lam : ℝ} (hlam : 0 < lam) {J : ι → ι → ℝ} (hJ : ∀ u v, 0 ≤ J u v)
    {i j : ι} {m : ℕ} (p : Fin (m + 1) → ι) (hp0 : p 0 = i) (hpl : p (Fin.last m) = j)
    (hstep : ∀ r : Fin m, 0 < J (p r.castSucc) (p r.succ)) :
    0 < ∫ x, monomial (Pi.single i 1 + Pi.single j 1) x * (pairEnergy J x) ^ m
      ∂Measure.pi (fun _ : ι => phi4SiteMeasure a lam) := by
  have hprob : IsProbabilityMeasure (phi4SiteMeasure a lam) := isProbabilityMeasure_phi4SiteMeasure a hlam
  let ν : ι → Measure ℝ := fun _ => phi4SiteMeasure a lam
  have hpair : ∀ x : ι → ℝ, (pairEnergy J x) ^ m = ∑ e : Fin m → ι × ι,
      (∏ r : Fin m, J (e r).1 (e r).2) * monomial (∑ r : Fin m, (Pi.single (e r).1 1 + Pi.single (e r).2 1)) x := fun x => by
    have hE : pairEnergy J x = ∑ q : ι × ι, J q.1 q.2 * monomial (Pi.single q.1 1 + Pi.single q.2 1) x := by
      unfold pairEnergy; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [monomial_add, monomial_single_one, monomial_single_one]; ring
    rw [hE, Fintype.sum_pow]; refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.prod_mul_distrib]; congr 1
    unfold monomial; rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun u _ => by rw [Finset.sum_apply, Finset.prod_pow_eq_pow_sum]
  have hrew : (fun x => monomial (Pi.single i 1 + Pi.single j 1) x * (pairEnergy J x) ^ m) =
      fun x => ∑ e : Fin m → ι × ι, (∏ r : Fin m, J (e r).1 (e r).2) *
        monomial ((Pi.single i 1 + Pi.single j 1) + ∑ r : Fin m, (Pi.single (e r).1 1 + Pi.single (e r).2 1)) x :=
    funext fun x => by
      rw [hpair x, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
      rw [monomial_add (Pi.single i 1 + Pi.single j 1)]; ring
  have hint_m : ∀ α : ι → ℕ, Integrable (monomial α) (Measure.pi ν) := fun α =>
    Integrable.fintype_prod fun u =>
      integrable_pow_of_integrable_exp_sq zero_lt_one (phi4SiteMeasure_integrable_exp_sq a hlam 1) (α u)
  rw [hrew, integral_finsetSum _ fun e _ => (hint_m _).const_mul _]
  let e₀ : Fin m → ι × ι := fun r => (p r.castSucc, p r.succ)
  have hterm_nn : ∀ e : Fin m → ι × ι, 0 ≤ ∫ x, (∏ r : Fin m, J (e r).1 (e r).2) *
      monomial ((Pi.single i 1 + Pi.single j 1) + ∑ r : Fin m, (Pi.single (e r).1 1 + Pi.single (e r).2 1)) x ∂Measure.pi ν :=
    fun e => by
      rw [integral_const_mul]
      exact mul_nonneg (Finset.prod_nonneg fun r _ => hJ _ _)
        (integral_monomial_nonneg (fun _ => phi4SiteMeasure_even a hlam) _)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun e _ => hterm_nn e) (Finset.mem_univ e₀))
  rw [integral_const_mul]
  refine mul_pos (Finset.prod_pos fun r _ => hstep r) ?_
  let β₀ : ι → ℕ := (Pi.single i 1 + Pi.single j 1) + ∑ r : Fin m, (Pi.single (e₀ r).1 1 + Pi.single (e₀ r).2 1)
  change 0 < ∫ x : ι → ℝ, ∏ u : ι, x u ^ (β₀ u) ∂Measure.pi ν
  rw [integral_fintype_prod_eq_prod (E := fun _ => ℝ) (f := fun u t => t ^ (β₀ u))]
  refine Finset.prod_pos fun u _ => ?_
  have heven_exp : β₀ u = 2 * ∑ k : Fin (m + 1), (Pi.single (p k) 1 : ι → ℕ) u := by
    let g : Fin (m + 1) → ℕ := fun k => (Pi.single (p k) 1 : ι → ℕ) u
    have h1 := Fin.sum_univ_castSucc g
    have h2 := Fin.sum_univ_succ g
    simp only [β₀, Pi.add_apply, Finset.sum_apply, e₀, g, hp0, hpl, Finset.sum_add_distrib] at h1 h2 ⊢; omega
  rw [heven_exp]; exact phi4SiteMeasure_integral_even_pow_pos a hlam _

private def walk1D (x y : ℤ) (k : ℕ) : ℤ := if x ≤ y then x + (k : ℤ) else x - (k : ℤ)

private lemma walk1D_zero (x y : ℤ) : walk1D x y 0 = x := by unfold walk1D; split_ifs <;> simp

private lemma walk1D_end (x y : ℤ) : walk1D x y (y - x).natAbs = y := by unfold walk1D; split_ifs <;> omega

private lemma walk1D_mem_Icc {x y : ℤ} {N : ℕ} (hx : -(N : ℤ) ≤ x ∧ x ≤ N)
    (hy : -(N : ℤ) ≤ y ∧ y ≤ N) {k : ℕ} (hk : k ≤ (y - x).natAbs) :
    -(N : ℤ) ≤ walk1D x y k ∧ walk1D x y k ≤ N := by unfold walk1D; split_ifs <;> omega

private lemma walk1D_step (x y : ℤ) (k : ℕ) : (walk1D x y k - walk1D x y (k + 1)).natAbs = 1 := by
  unfold walk1D; split_ifs <;> omega

/-- **Strict Positivity on Connected Lattice Boxes (`phi4_2d_corr_pos_of_box`):**
for `0 < lam`, `0 < β`, and any `i, j ∈ latticeBox N`, `0 < ⟨x_i x_j⟩_{latticeBox N}`. -/
theorem phi4_2d_corr_pos_of_box (a : ℝ) {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (N : ℕ)
    {i j : ℤ × ℤ} (hi : i ∈ latticeBox N) (hj : j ∈ latticeBox N) :
    0 < latMoment a lam β (latticeBox N) (fun u => (Pi.single i 1 + Pi.single j 1 : ℤ × ℤ → ℕ) u.1) := by
  have : IsProbabilityMeasure (phi4SiteMeasure a lam) := isProbabilityMeasure_phi4SiteMeasure a hlam
  let Λ := latticeBox N
  let J : ↥Λ → ↥Λ → ℝ := fun u v => nnCoupling β u.1 v.1
  have hν : FerroIntegrable (fun _ : ↥Λ => phi4SiteMeasure a lam) J :=
    ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => hlam) J
  have hi_x : -(N : ℤ) ≤ i.1 ∧ i.1 ≤ N := Finset.mem_Icc.mp (Finset.mem_product.mp hi).1
  have hi_y : -(N : ℤ) ≤ i.2 ∧ i.2 ≤ N := Finset.mem_Icc.mp (Finset.mem_product.mp hi).2
  have hj_x : -(N : ℤ) ≤ j.1 ∧ j.1 ≤ N := Finset.mem_Icc.mp (Finset.mem_product.mp hj).1
  have hj_y : -(N : ℤ) ≤ j.2 ∧ j.2 ≤ N := Finset.mem_Icc.mp (Finset.mem_product.mp hj).2
  let dx : ℕ := (j.1 - i.1).natAbs; let dy : ℕ := (j.2 - i.2).natAbs
  let pt : Fin (dx + dy + 1) → ℤ × ℤ := fun k =>
    if k.1 ≤ dx then (walk1D i.1 j.1 k.1, i.2) else (j.1, walk1D i.2 j.2 (k.1 - dx))
  have hpt_mem : ∀ k : Fin (dx + dy + 1), pt k ∈ Λ := fun k => by
    dsimp only [pt, Λ, latticeBox]; simp only [Finset.mem_product, Finset.mem_Icc]
    split_ifs with hle
    · exact ⟨walk1D_mem_Icc hi_x hj_x hle, hi_y⟩
    · exact ⟨hj_x, walk1D_mem_Icc hi_y hj_y (by omega)⟩
  let p : Fin (dx + dy + 1) → ↥Λ := fun k => ⟨pt k, hpt_mem k⟩
  have hp0 : p 0 = ⟨i, hi⟩ := Subtype.ext (by
    dsimp only [p, pt]; simp [walk1D_zero])
  have hpl : p (Fin.last (dx + dy)) = ⟨j, hj⟩ := Subtype.ext (by
    dsimp only [p, pt, Fin.last]
    split_ifs with hle
    · have hdy0 : dy = 0 := by omega
      have hdx : dx + dy = dx := by omega
      rw [hdx, walk1D_end]; ext; · rfl
      · dsimp only [dy] at hdy0; omega
    · rw [Nat.add_sub_cancel_left, walk1D_end])
  have hstep : ∀ r : Fin (dx + dy), 0 < J (p r.castSucc) (p r.succ) := fun r => by
    dsimp only [J]; rw [nnCoupling_eq_ite_l1Dist]
    have hd : l1Dist (pt r.castSucc) (pt r.succ) = 1 := by
      dsimp only [pt, l1Dist]; simp only [Fin.val_castSucc, Fin.val_succ]
      by_cases h1 : r.1 < dx
      · rw [if_pos (by omega), if_pos (by omega)]; simp [walk1D_step]
      · by_cases h2 : r.1 = dx
        · rw [if_pos (by omega), if_neg (by omega), h2, walk1D_end, show dx + 1 - dx = 1 by omega]
          simpa [walk1D_zero] using walk1D_step i.2 j.2 0
        · rw [if_neg (by omega), if_neg (by omega), show r.1 + 1 - dx = (r.1 - dx) + 1 by omega]
          simp [walk1D_step]
    rw [if_pos hd]; exact hβ
  have heq : (fun u : ↥Λ => (Pi.single i 1 + Pi.single j 1 : ℤ × ℤ → ℕ) u.1) =
      Pi.single (⟨i, hi⟩ : ↥Λ) 1 + Pi.single (⟨j, hj⟩ : ↥Λ) 1 := by
    ext u; simp only [Pi.add_apply, Pi.single_apply, Subtype.ext_iff]
  have hZ : 0 < ferroPartition (fun _ : ↥Λ => phi4SiteMeasure a lam) J := ferroPartition_pos hν
  have hterm := integral_two_mul_pairEnergy_pow_pos a hlam (fun u v => nnCoupling_nonneg hβ.le u.1 v.1) p hp0 hpl hstep
  have hge := ferroUnnormExpect_ge_term (ν := fun _ : ↥Λ => phi4SiteMeasure a lam)
    (fun _ => phi4SiteMeasure_even a hlam) (fun u v => nnCoupling_nonneg hβ.le u.1 v.1) hν
    (Pi.single (⟨i, hi⟩ : ↥Λ) 1 + Pi.single (⟨j, hj⟩ : ↥Λ) 1) (dx + dy)
  unfold latMoment ferroMoment; rw [heq, integral_ferroMeasure_eq hν]
  exact mul_pos (inv_pos.mpr hZ) (lt_of_lt_of_le
    (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))) hterm) hge)

/-- Infinite-volume strict positivity `0 < S^∞(δ_i + δ_j)` for `IsSmallHopping2D a lam β` and `0 < β`. -/
theorem phi4LatSchwinger_two_pos {a lam β : ℝ} (h : IsSmallHopping2D a lam β) (hβ : 0 < β)
    (i j : ℤ × ℤ) : 0 < phi4LatSchwinger a lam β (Finsupp.single i 1 + Finsupp.single j 1) := by
  let N : ℕ := max (max i.1.natAbs i.2.natAbs) (max j.1.natAbs j.2.natAbs)
  have hi : i ∈ latticeBox N := by simp only [latticeBox, Finset.mem_product, Finset.mem_Icc, N]; omega
  have hj : j ∈ latticeBox N := by simp only [latticeBox, Finset.mem_product, Finset.mem_Icc, N]; omega
  have hprob : IsProbabilityMeasure (phi4SiteMeasure a lam) := isProbabilityMeasure_phi4SiteMeasure a h.2.1
  let α : LatMultiIdx := Finsupp.single i 1 + Finsupp.single j 1
  have hpos := phi4_2d_corr_pos_of_box a h.2.1 hβ N hi hj
  have hmono := ferroMoment_monotone_volume (ν := fun _ => phi4SiteMeasure a lam) (J := nnCoupling β)
    (fun _ => phi4SiteMeasure_even a h.2.1) (nnCoupling_nonneg h.2.2.1)
    (latticeBox_subset_symmLatticeBox N)
    (ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => h.2.1) _) (α := fun u => α u)
    (fun u hu => by
      simp only [α, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      have h1 : i ≠ u := fun he => hu (he ▸ hi); have h2 : j ≠ u := fun he => hu (he ▸ hj)
      simp [h1, h2])
  have hle_inf := (tendsto_phi4LatSchwinger h α).2.2.2 N (fun u hu => latticeBox_subset_symmLatticeBox N (by
    have hne : α u ≠ 0 := Finsupp.mem_support_iff.mp hu
    by_cases h1 : i = u
    · exact h1 ▸ hi
    · by_cases h2 : j = u
      · exact h2 ▸ hj
      · exfalso; apply hne; simp [α, h1, h2]))
  have heq : latMoment a lam β (latticeBox N) (fun u => (Pi.single i 1 + Pi.single j 1 : ℤ × ℤ → ℕ) u.1) =
      volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) (latticeBox N) (fun u => α u) := by
    unfold latMoment volumeMoment; congr 1; ext u
    simp only [α, Pi.add_apply, Finsupp.coe_add, Pi.single_apply, Finsupp.single_apply]
    by_cases h1 : i = u.1 <;> by_cases h2 : j = u.1 <;> simp [h1, h2, eq_comm]
  linarith [heq ▸ hpos]

/-! ### 3. Concrete Non-Vacuous Benchmark Witness (`a = 1`, `lam = 1`, `β = 1 / 8`) -/

/-- Concrete small-hopping witness at `a = 1`, `lam = 1`, `β = 1 / 8`:
`4 * β / a = 1 / 2 < 1`, explicit mass gap `μ = Real.log 2 > 0`, `β * σ₂(1, 1) < 1 / 8`,
uniform exponential decay `0 ≤ ⟨x_0 x_k⟩_Λ ≤ (1 / 2) ^ ‖k‖₁` across all finite subsets `Λ`,
strict positivity `0 < ⟨x_0 x_k⟩_{latticeBox N} ≤ 1 * (1 / 2) ^ ‖k‖₁` on every connected box
containing `0` and `k`, infinite-volume strict positivity + decay, and transfer-operator
mass gap `‖(T ^ n) u‖ ≤ exp (-Real.log 2 * n) * ‖u‖` + unique vacuum. -/
theorem phi4_2d_lattice_small_hopping_witness_a1_lam1_beta18 :
    ∃ h : IsSmallHopping2D 1 1 (1 / 8),
      smallHoppingRatio 1 (1 / 8) = 1 / 2 ∧
      smallHoppingGap 1 (1 / 8) = Real.log 2 ∧
      0 < smallHoppingGap 1 (1 / 8) ∧
      (1 / 8 : ℝ) * phi4SiteVariance 1 1 < 1 / 8 ∧
      (∀ (Λ : Finset (ℤ × ℤ)) (k : ℤ × ℤ), (0, 0) ∈ Λ → k ∈ Λ →
        0 ≤ latMoment 1 1 (1 / 8) Λ (fun u => (Pi.single (0, 0) 1 + Pi.single k 1 : ℤ × ℤ → ℕ) u.1) ∧
          latMoment 1 1 (1 / 8) Λ (fun u => (Pi.single (0, 0) 1 + Pi.single k 1 : ℤ × ℤ → ℕ) u.1) ≤
            1 * ((1 / 2 : ℝ) ^ (l1Dist (0, 0) k))) ∧
      (∀ (N : ℕ) (k : ℤ × ℤ), k ∈ latticeBox N →
        0 < latMoment 1 1 (1 / 8) (latticeBox N) (fun u => (Pi.single (0, 0) 1 + Pi.single k 1 : ℤ × ℤ → ℕ) u.1) ∧
          latMoment 1 1 (1 / 8) (latticeBox N) (fun u => (Pi.single (0, 0) 1 + Pi.single k 1 : ℤ × ℤ → ℕ) u.1) ≤
            1 * ((1 / 2 : ℝ) ^ (l1Dist (0, 0) k))) ∧
      (∀ k : ℤ × ℤ,
        0 < phi4LatSchwinger 1 1 (1 / 8) (Finsupp.single (0, 0) 1 + Finsupp.single k 1) ∧
          phi4LatSchwinger 1 1 (1 / 8) (Finsupp.single (0, 0) 1 + Finsupp.single k 1) ≤
            1 * ((1 / 2 : ℝ) ^ (l1Dist (0, 0) k))) ∧
      (∀ (n : ℕ) (u : Phi4LatOSHilbert h), u ∈ (ℝ ∙ phi4LatOSVacuum h)ᗮ →
        ‖((phi4LatTransferCLM h) ^ n) u‖ ≤ Real.exp (-Real.log 2 * n) * ‖u‖) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ u : Phi4LatOSHilbert h,
        ((phi4LatTransferCLM h) ^ n) u = u ↔ u ∈ ℝ ∙ phi4LatOSVacuum h) := by
  have h : IsSmallHopping2D 1 1 (1 / 8) := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hratio : smallHoppingRatio 1 (1 / 8) = 1 / 2 := by unfold smallHoppingRatio; norm_num
  have hgap : smallHoppingGap 1 (1 / 8) = Real.log 2 := by
    unfold smallHoppingGap; rw [show (4 * (1 / 8 : ℝ) / 1) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hden : (2 * (1 : ℝ) - 8 * (1 / 8))⁻¹ = 1 := by norm_num
  refine ⟨h, hratio, hgap, hgap ▸ Real.log_pos (by norm_num), isSmallHopping2D_beta_mul_var_lt h,
    fun Λ k h0 hk => ?_, fun N k hk => ?_, fun k => ?_, fun n u hu => ?_, fun n hn u => ?_⟩
  · have hd := phi4_2d_lattice_small_hopping_exp_decay h Λ h0 hk
    simpa only [latMoment, volumeMoment, hden, hratio] using hd
  · have h0 : (0, 0) ∈ latticeBox N := by simp [latticeBox]
    have hd := (phi4_2d_lattice_small_hopping_exp_decay h (latticeBox N) h0 hk).2
    rw [hden, hratio] at hd
    exact ⟨phi4_2d_corr_pos_of_box 1 (by norm_num) (by norm_num) N h0 hk, hd⟩
  · have hd := (phi4LatSchwinger_two_exp_decay h (0, 0) k).2
    rw [hden, hratio] at hd
    exact ⟨phi4LatSchwinger_two_pos h (by norm_num) (0, 0) k, hd⟩
  · simpa only [hgap] using phi4_2d_lattice_small_hopping_mass_gap_exp h (by norm_num) n u hu
  · exact phi4_2d_lattice_small_hopping_unique_vacuum h hn u

end

end SymmetryPhysics.QFT2D.Phi42D
