/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.FreeDiracSpectral4D
import EverythingIsALie.Spacetime.Wightman.FreeScalarWightmanInstance4D

/-!
# 4D Free Massive Dirac Field Operators & Full Schwartz Microcausality

Constructs the Schwartz-smeared 4D free massive Dirac field operators `diracDomainOp hm` and
Hilbert-space adjoint `diracAdjDomainOp hm` on the dense finite-particle fermionic Fock domain
`fermionicFockDomain m` (`m > 0`) and establishes:

1. **CAR Linearity Helpers:** Proves linearity of `fermiCreate m` and conjugate-linearity of
   `fermiAnnihil m` in the 1-particle `Lp` test vector.
2. **Schwartz-to-`DiracTestFn4D`, `diracDagField`, & Hilbert-Adjoint Domain Operators:** Bridges
   every Schwartz test function `f : TestFn4D` into `DiracTestFn4D hm`, constructs the exact
   Hilbert adjoint `diracDagField hm β g = ∑ γ, γ⁰_{γ β} • diracBarField hm γ g`, and proves
   `diracDomainOp_adj`.
3. **Full Schwartz Spacelike Anticommutativity:** Proves `spacelikeSeparated_coordDeriv` and
   full-generality Schwartz operator anticommutativity `diracDomainOp_spacelike_anticomm`.
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner EverythingIsALie.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology
open _root_.Complex hiding eta
open scoped Classical Matrix InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Fermionic CAR Linearity & `Lp` Helpers -/

lemma createRaw_memLp_fermi {m : ℝ} {n : ℕ}
    (ψ : Lp ℂ 2 (diracModeMeasure m)) (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) :
    MemLp (createRaw (diracModeMeasure m) false ψ f) 2 (prodMeasure (diracModeMeasure m) (n + 1)) := by
  have hterm (k : Fin (n + 1)) :
      MemLp (fun x : Fin (n + 1) → DiracModeIdx => statSign false ^ k.val * (ψ (x k) * f (x ∘ k.succAbove)))
        2 (prodMeasure (diracModeMeasure m) (n + 1)) := by
    have hprod : MemLp (fun p : DiracModeIdx × (Fin n → DiracModeIdx) => ψ p.1 * f p.2) 2
        ((diracModeMeasure m).prod (prodMeasure (diracModeMeasure m) n)) :=
      (memLp_two_iff_integrable_sq_norm ((Lp.aestronglyMeasurable ψ).comp_fst.mul (Lp.aestronglyMeasurable f).comp_snd)).mpr
        (((Lp.memLp ψ).norm.integrable_sq.mul_prod (Lp.memLp f).norm.integrable_sq).congr
          (ae_of_all _ fun p => by simp only [Pi.mul_apply, norm_mul, mul_pow]))
    exact (hprod.comp_measurePreserving (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => diracModeMeasure m) k)).const_mul _
  unfold createRaw; refine ((memLp_finsetSum Finset.univ fun k _ => hterm k).ae_eq (ae_of_all _ fun x =>
    Finset.sum_congr rfl fun k _ => by ring)).const_mul _

lemma createSector_coeFn_fermi {m : ℝ} {n : ℕ}
    (ψ : Lp ℂ 2 (diracModeMeasure m)) (f : SectorLp (diracModeMeasure m) false n) :
    (createSector (diracModeMeasure m) false ψ f).1 =ᵐ[prodMeasure (diracModeMeasure m) (n + 1)]
      createRaw (diracModeMeasure m) false ψ f.1 := (createRaw_memLp_fermi ψ f.1).coeFn_toLp
lemma qmp_eval_fermi (m : ℝ) {n : ℕ} (k : Fin (n + 1)) :
    Measure.QuasiMeasurePreserving (fun x : Fin (n + 1) → DiracModeIdx => x k)
      (prodMeasure (diracModeMeasure m) (n + 1)) (diracModeMeasure m) :=
  (Measure.quasiMeasurePreserving_fst (μ := diracModeMeasure m) (ν := prodMeasure (diracModeMeasure m) n)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => diracModeMeasure m) k).quasiMeasurePreserving
lemma qmp_succAbove_fermi (m : ℝ) {n : ℕ} (k : Fin (n + 1)) :
    Measure.QuasiMeasurePreserving (fun x : Fin (n + 1) → DiracModeIdx => x ∘ k.succAbove)
      (prodMeasure (diracModeMeasure m) (n + 1)) (prodMeasure (diracModeMeasure m) n) :=
  (Measure.quasiMeasurePreserving_snd (μ := diracModeMeasure m) (ν := prodMeasure (diracModeMeasure m) n)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => diracModeMeasure m) k).quasiMeasurePreserving
lemma fermiCreate_add (m : ℝ) (ψ χ : Lp ℂ 2 (diracModeMeasure m)) (Φ : FermionicFockDom m) :
    fermiCreate m (ψ + χ) Φ = fermiCreate m ψ Φ + fermiCreate m χ Φ := by
  have hsec {n : ℕ} (f : SectorLp (diracModeMeasure m) false n) :
      createSector (diracModeMeasure m) false (ψ + χ) f =
        createSector (diracModeMeasure m) false ψ f + createSector (diracModeMeasure m) false χ f := by
    apply Subtype.ext; apply Lp.ext
    filter_upwards [createSector_coeFn_fermi (ψ + χ) f,
      Lp.coeFn_add (createSector (diracModeMeasure m) false ψ f).1 (createSector (diracModeMeasure m) false χ f).1,
      createSector_coeFn_fermi ψ f, createSector_coeFn_fermi χ f,
      ae_all_iff.mpr fun k : Fin (n + 1) => (qmp_eval_fermi m k).ae (Lp.coeFn_add ψ χ)] with x h12 ha h1 h2 hψ
    change (createSector (diracModeMeasure m) false (ψ + χ) f).1 x =
      ((createSector (diracModeMeasure m) false ψ f).1 + (createSector (diracModeMeasure m) false χ f).1) x
    rw [h12, ha, Pi.add_apply, h1, h2]; unfold createRaw; rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ => by rw [hψ k, Pi.add_apply]; ring
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ _ _ ih => simp only [map_add, ih, createOp_single, hsec, DFinsupp.single_add]; abel
lemma fermiCreate_smul (m : ℝ) (c : ℂ) (ψ : Lp ℂ 2 (diracModeMeasure m)) (Φ : FermionicFockDom m) :
    fermiCreate m (c • ψ) Φ = c • fermiCreate m ψ Φ := by
  have hsec {n : ℕ} (f : SectorLp (diracModeMeasure m) false n) :
      createSector (diracModeMeasure m) false (c • ψ) f = c • createSector (diracModeMeasure m) false ψ f := by
    apply Subtype.ext; apply Lp.ext
    filter_upwards [createSector_coeFn_fermi (c • ψ) f,
      Lp.coeFn_smul c (createSector (diracModeMeasure m) false ψ f).1, createSector_coeFn_fermi ψ f,
      ae_all_iff.mpr fun k : Fin (n + 1) => (qmp_eval_fermi m k).ae (Lp.coeFn_smul c ψ)] with x h1 hs h2 hψ
    change (createSector (diracModeMeasure m) false (c • ψ) f).1 x = (c • (createSector (diracModeMeasure m) false ψ f).1) x
    rw [h1, hs, Pi.smul_apply, h2, smul_eq_mul]; unfold createRaw; rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hψ k, Pi.smul_apply, smul_eq_mul]; ring
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ _ _ ih =>
    simp only [map_add, ih, createOp_single, hsec, DFinsupp.single_smul]; exact DFinsupp.ext fun k => by simp [smul_add]
lemma fermiAnnihil_add (m : ℝ) (ψ χ : Lp ℂ 2 (diracModeMeasure m)) (Φ : FermionicFockDom m) :
    fermiAnnihil m (ψ + χ) Φ = fermiAnnihil m ψ Φ + fermiAnnihil m χ Φ := by
  have hsec {n : ℕ} (f : SectorLp (diracModeMeasure m) false (n + 1)) :
      annihilSector (diracModeMeasure m) false (ψ + χ) f =
        annihilSector (diracModeMeasure m) false ψ f + annihilSector (diracModeMeasure m) false χ f := by
    refine ext_inner_left ℂ fun h => ?_
    have hc : createSector (diracModeMeasure m) false (ψ + χ) h =
        createSector (diracModeMeasure m) false ψ h + createSector (diracModeMeasure m) false χ h := by
      simpa [createOp_single] using congr_arg (fun Ψ : FermionicFockDom m => Ψ (n + 1)) (fermiCreate_add m ψ χ (DFinsupp.single n h))
    change ⟪h.1, (annihilSector (diracModeMeasure m) false (ψ + χ) f).1⟫_ℂ =
      ⟪h.1, (annihilSector (diracModeMeasure m) false ψ f).1 + (annihilSector (diracModeMeasure m) false χ f).1⟫_ℂ
    rw [← inner_createSector_left, inner_add_right, ← inner_createSector_left, ← inner_createSector_left, ← inner_add_left, hc]; rfl
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ _ _ ih => cases n with
    | zero => simp [ih]
    | succ k => simp only [map_add, ih, annihilOp_single_succ, hsec, DFinsupp.single_add]; abel
lemma fermiAnnihil_smul (m : ℝ) (c : ℂ) (ψ : Lp ℂ 2 (diracModeMeasure m)) (Φ : FermionicFockDom m) :
    fermiAnnihil m (c • ψ) Φ = star c • fermiAnnihil m ψ Φ := by
  have hsec {n : ℕ} (f : SectorLp (diracModeMeasure m) false (n + 1)) :
      annihilSector (diracModeMeasure m) false (c • ψ) f = star c • annihilSector (diracModeMeasure m) false ψ f := by
    refine ext_inner_left ℂ fun h => ?_
    have hc : createSector (diracModeMeasure m) false (c • ψ) h = c • createSector (diracModeMeasure m) false ψ h := by
      simpa [createOp_single] using congr_arg (fun Ψ : FermionicFockDom m => Ψ (n + 1)) (fermiCreate_smul m c ψ (DFinsupp.single n h))
    change ⟪h.1, (annihilSector (diracModeMeasure m) false (c • ψ) f).1⟫_ℂ =
      ⟪h.1, star c • (annihilSector (diracModeMeasure m) false ψ f).1⟫_ℂ
    rw [← inner_createSector_left, inner_smul_right, ← inner_createSector_left, hc]
    change ⟪c • (createSector (diracModeMeasure m) false ψ h).1, f.1⟫_ℂ = starRingEnd ℂ c * _; exact inner_smul_left _ _ _
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ _ _ ih => cases n with
    | zero => simp [ih]
    | succ k => simp only [map_add, ih, annihilOp_single_succ, hsec, DFinsupp.single_smul]; exact DFinsupp.ext fun j => by simp [smul_add]
lemma fermiCreate_finsetSum {ι : Type*} (s : Finset ι) (m : ℝ) (ψ : ι → Lp ℂ 2 (diracModeMeasure m)) (Φ : FermionicFockDom m) :
    fermiCreate m (∑ i ∈ s, ψ i) Φ = ∑ i ∈ s, fermiCreate m (ψ i) Φ := by
  induction s using Finset.induction_on with
  | empty => have h0 := fermiCreate_smul m (0 : ℂ) 0 Φ; rw [zero_smul] at h0; simpa using h0.trans (DFinsupp.ext fun k => by simp)
  | insert a s ha ih => rw [Finset.sum_insert ha, fermiCreate_add, ih, Finset.sum_insert ha]
lemma fermiAnnihil_finsetSum {ι : Type*} (s : Finset ι) (m : ℝ) (ψ : ι → Lp ℂ 2 (diracModeMeasure m)) (Φ : FermionicFockDom m) :
    fermiAnnihil m (∑ i ∈ s, ψ i) Φ = ∑ i ∈ s, fermiAnnihil m (ψ i) Φ := by
  induction s using Finset.induction_on with
  | empty => have h0 := fermiAnnihil_smul m (0 : ℂ) 0 Φ; rw [zero_smul, star_zero] at h0; simpa using h0.trans (DFinsupp.ext fun k => by simp)
  | insert a s ha ih => rw [Finset.sum_insert ha, fermiAnnihil_add, ih, Finset.sum_insert ha]

lemma lp_fin4_sum_coeFn {m : ℝ} (c : Fin 4 → ℂ) (v : Fin 4 → Lp ℂ 2 (diracModeMeasure m)) :
    ((∑ γ : Fin 4, c γ • v γ : Lp ℂ 2 (diracModeMeasure m)) : DiracModeIdx → ℂ) =ᵐ[diracModeMeasure m]
      fun x => ∑ γ : Fin 4, c γ * v γ x := by
  rw [Fin.sum_univ_four]
  filter_upwards [Lp.coeFn_add (c 0 • v 0 + c 1 • v 1 + c 2 • v 2) (c 3 • v 3),
    Lp.coeFn_add (c 0 • v 0 + c 1 • v 1) (c 2 • v 2), Lp.coeFn_add (c 0 • v 0) (c 1 • v 1),
    Lp.coeFn_smul (c 0) (v 0), Lp.coeFn_smul (c 1) (v 1),
    Lp.coeFn_smul (c 2) (v 2), Lp.coeFn_smul (c 3) (v 3)] with x ha3 ha2 ha1 hs0 hs1 hs2 hs3
  simp only [ha3, ha2, ha1, Pi.add_apply, hs0, hs1, hs2, hs3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]

/-! ### Section 2: Schwartz-to-`DiracTestFn4D`, `diracDagField`, & Hilbert-Adjoint Domain Operators -/

private lemma spinor_diag_bound {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) (α : Fin 4) :
    ((diracPosProj hm q * diracGamma 0) α α).re ≤ 2 * omegaMass m q ∧
    ((diracNegProj hm q * diracGamma 0) α α).re ≤ 2 * omegaMass m q := by
  have hq3 : |q 2| ≤ omegaMass m q := by
    have hsq := onShellFourMom_minkNormSq hm q
    rw [minkNormSq_eq, onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three] at hsq
    rw [abs_le]; constructor <;> nlinarith [massShellEnergy_pos hm q, sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg m]
  have hp : ((diracPosProj hm q * diracGamma 0) α α).re = if α = 0 ∨ α = 3 then omegaMass m q + q 2 else omegaMass m q - q 2 := by
    fin_cases α <;> (simp [diracPosProj, diracSlash, diracGamma, block4, pauliSigma, pauliSigmaBar, etaDiag,
      Matrix.mul_apply, Fin.sum_univ_four, onShellFourMom_zero, onShellFourMom_three]; try ring)
  have hn : ((diracNegProj hm q * diracGamma 0) α α).re = if α = 0 ∨ α = 3 then omegaMass m q + q 2 else omegaMass m q - q 2 := by
    fin_cases α <;> (simp [diracNegProj, diracSlash, diracGamma, block4, pauliSigma, pauliSigmaBar, etaDiag,
      Matrix.mul_apply, Fin.sum_univ_four, onShellFourMom_zero, onShellFourMom_three]; try ring)
  rw [hp, hn]; split_ifs <;> exact ⟨by linarith [le_abs_self (q 2), neg_le_abs (q 2)], by linarith [le_abs_self (q 2), neg_le_abs (q 2)]⟩

private lemma norm_sq_col_le_diag (M : Matrix (Fin 4) (Fin 4) ℂ) (α : Fin 4) (s : Fin 2)
    (h2 : M α 2 = 0) (h3 : M α 3 = 0) :
    ‖M α ⟨s.val, by omega⟩‖ ^ 2 ≤ ((M * Mᴴ) α α).re := by
  have hsum : ∑ s' : Fin 2, ‖M α ⟨s'.val, by omega⟩‖ ^ 2 = ((M * Mᴴ) α α).re := by
    rw [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, h2, h3, zero_mul, add_zero, Complex.add_re]
    congr 1
    · change ‖M α 0‖ ^ 2 = _; rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    · change ‖M α 1‖ ^ 2 = _; rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact (Finset.single_le_sum (f := fun s' : Fin 2 => ‖M α ⟨s'.val, by omega⟩‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ s)).trans_eq hsum

lemma norm_sq_uSpinor_le {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) (s : Fin 2) (α : Fin 4) :
    ‖uSpinor hm q s α‖ ^ 2 ≤ 2 * omegaMass m q :=
  (norm_sq_col_le_diag (diracUMat hm q) α s
    (by fin_cases α <;> simp [diracUMat, diracSpinorMat, block4])
    (by fin_cases α <;> simp [diracUMat, diracSpinorMat, block4])).trans
    (by rw [← diracPosProj_mul_gamma0_eq]; exact (spinor_diag_bound hm q α).1)

lemma norm_sq_vSpinor_le {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) (s : Fin 2) (α : Fin 4) :
    ‖vSpinor hm q s α‖ ^ 2 ≤ 2 * omegaMass m q :=
  (norm_sq_col_le_diag (diracVMat hm q) α s
    (by fin_cases α <;> simp [diracVMat, diracSpinorMat, block4])
    (by fin_cases α <;> simp [diracVMat, diracSpinorMat, block4])).trans
    (by rw [← diracNegProj_mul_gamma0_eq]; exact (spinor_diag_bound hm q α).2)

private lemma continuous_diracSpinorMat_boost {m : ℝ} (hm : 0 < m) :
    Continuous fun q : Fin 3 → ℝ => diracSpinorMat (massiveBoost hm (massShellChart hm q)) := by
  have hcomp (μ : Fin 4) : Continuous fun q : Fin 3 → ℝ => (massShellChart hm q).1 μ :=
    (continuous_apply μ).comp (continuous_onShellFourMom hm)
  have hden : Continuous fun q : Fin 3 → ℝ => (Real.sqrt (2 * m * ((massShellChart hm q).1 0 + m)) : ℂ)⁻¹ :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.mul ((hcomp 0).add continuous_const)))).inv₀
      fun q => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (by positivity) (add_pos (massShellChart hm q).2.2 hm))).ne'
  have hLent (r c : Fin 2) : Continuous fun q : Fin 3 → ℝ => (massiveBoost hm (massShellChart hm q)).1 r c :=
    (continuous_apply c).comp ((continuous_apply r).comp (hden.smul ((continuous_pi fun i => continuous_pi fun j => by
      fin_cases i <;> fin_cases j
      · exact Complex.continuous_ofReal.comp ((hcomp 0).add (hcomp 3))
      · exact (Complex.continuous_ofReal.comp (hcomp 1)).sub ((Complex.continuous_ofReal.comp (hcomp 2)).mul continuous_const)
      · exact (Complex.continuous_ofReal.comp (hcomp 1)).add ((Complex.continuous_ofReal.comp (hcomp 2)).mul continuous_const)
      · exact Complex.continuous_ofReal.comp ((hcomp 0).sub (hcomp 3))).add continuous_const)))
  have hsl2_inv (B : SL2C) : (B⁻¹).1 = Matrix.adjugate B.1 := by
    have h1 : B.1 * Matrix.adjugate B.1 = 1 := by rw [Matrix.mul_adjugate, B.2, one_smul]
    calc (B⁻¹).1 = ((B⁻¹).1 * B.1) * Matrix.adjugate B.1 := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = Matrix.adjugate B.1 := by rw [show (B⁻¹).1 * B.1 = 1 from congr_arg Subtype.val (inv_mul_cancel B), Matrix.one_mul]
  have hLinv (r c : Fin 2) : Continuous fun q : Fin 3 → ℝ => ((massiveBoost hm (massShellChart hm q))⁻¹).1 r c := by
    simp_rw [hsl2_inv]; fin_cases r <;> fin_cases c
    · exact (hLent 1 1).congr fun _ => by simp [Matrix.adjugate_fin_two]
    · exact (hLent 0 1).neg.congr fun _ => by simp [Matrix.adjugate_fin_two]
    · exact (hLent 1 0).neg.congr fun _ => by simp [Matrix.adjugate_fin_two]
    · exact (hLent 0 0).congr fun _ => by simp [Matrix.adjugate_fin_two]
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp only [diracSpinorMat, block4, Matrix.conjTranspose_apply, Matrix.zero_apply]
  all_goals first | exact continuous_const | exact hLent _ _ | exact Complex.continuous_conj.comp (hLinv _ _)

private lemma continuous_uSpinor {m : ℝ} (hm : 0 < m) (s : Fin 2) (α : Fin 4) :
    Continuous fun q : Fin 3 → ℝ => uSpinor hm q s α := by
  have hent (k : Fin 4) : Continuous fun q : Fin 3 → ℝ => diracSpinorMat (massiveBoost hm (massShellChart hm q)) α k :=
    (continuous_apply k).comp ((continuous_apply α).comp (continuous_diracSpinorMat_boost hm))
  have heq : (fun q : Fin 3 → ℝ => uSpinor hm q s α) = fun q =>
      ((Real.sqrt m : ℝ) : ℂ) * ∑ k : Fin 4, diracSpinorMat (massiveBoost hm (massShellChart hm q)) α k *
        block4 1 0 1 0 k ⟨s.val, by omega⟩ := funext fun q => by
    simp [uSpinor, diracUMat, Matrix.mul_apply]
  rw [heq]; exact continuous_const.mul (continuous_finsetSum _ fun k _ => (hent k).mul continuous_const)

private lemma continuous_vSpinor {m : ℝ} (hm : 0 < m) (s : Fin 2) (α : Fin 4) :
    Continuous fun q : Fin 3 → ℝ => vSpinor hm q s α := by
  have hent (k : Fin 4) : Continuous fun q : Fin 3 → ℝ => diracSpinorMat (massiveBoost hm (massShellChart hm q)) α k :=
    (continuous_apply k).comp ((continuous_apply α).comp (continuous_diracSpinorMat_boost hm))
  have heq : (fun q : Fin 3 → ℝ => vSpinor hm q s α) = fun q =>
      ((Real.sqrt m : ℝ) : ℂ) * ∑ k : Fin 4, diracSpinorMat (massiveBoost hm (massShellChart hm q)) α k *
        block4 1 0 (-1) 0 k ⟨s.val, by omega⟩ := funext fun q => by
    simp [vSpinor, diracVMat, Matrix.mul_apply]
  rw [heq]; exact continuous_const.mul (continuous_finsetSum _ fun k _ => (hent k).mul continuous_const)

/-- Continuous linear spatial differential operator `(1 - ∂₁²)(1 - ∂₂²)(1 - ∂₃²)` on `TestFn4D`. -/
def schwartzSpatialDiffCLM : TestFn4D →L[ℂ] TestFn4D :=
  let L (μ : Fin 4) : TestFn4D →L[ℂ] TestFn4D :=
    ContinuousLinearMap.id ℂ TestFn4D -
      (LineDeriv.lineDerivOpCLM ℂ TestFn4D (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ))).comp
        (LineDeriv.lineDerivOpCLM ℂ TestFn4D (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)))
  (L 1).comp ((L 2).comp (L 3))

private lemma hasDerivAt_update_coord_d (x : Momentum) (μ : Fin 4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update x μ s) (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)) t :=
  hasDerivAt_pi.mpr fun ν => by
    by_cases hν : ν = μ; · subst hν; simpa [Function.update] using hasDerivAt_id' t
    · simpa [Function.update, hν] using hasDerivAt_const t (x ν)

private lemma integrable_phase_mul_schwartz (p : Momentum) (u : TestFn4D) :
    Integrable (fun x : Momentum => Complex.exp (I * (minkDot p x : ℂ)) * u x) volume :=
  u.integrable.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (by unfold minkDot; fun_prop)))).aestronglyMeasurable.mul u.continuous.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      change ‖Complex.exp (I * (minkDot p x : ℂ)) * u x‖ ≤ ‖u x‖
      rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])

lemma omegaMass_mul_norm_sq_fourierOnShell_le {m : ℝ} (hm : 0 < m) (f : TestFn4D) (q : Fin 3 → ℝ) :
    2 * omegaMass m q * ‖fourierOnShell hm f q‖ ^ 2 ≤
      2 * (m ^ 2 + 1) * (∫ x : Momentum, ‖schwartzSpatialDiffCLM f x‖) ^ 2 * ∏ i : Fin 3, (1 + q i ^ 2)⁻¹ := by
  have h1sq (μ : Fin 4) (h : TestFn4D) (p : Momentum) :
      fourier4D (⇑(h - schwartzCoordDeriv μ (schwartzCoordDeriv μ h))) p = ((1 + p μ ^ 2 : ℝ) : ℂ) * fourier4D h p := by
    have hdiff (u : TestFn4D) (x : Momentum) : Differentiable ℝ (fun t : ℝ => u (Function.update x μ t)) := fun t =>
      ((u.hasFDerivAt _).comp_hasDerivAt t (hasDerivAt_update_coord_d x μ t)).differentiableAt
    have h2 : fourier4D (schwartzCoordDeriv μ (schwartzCoordDeriv μ h)) p = -((p μ ^ 2 : ℝ) : ℂ) * fourier4D h p := by
      rw [← coordDeriv_schwartz_eq, ← coordDeriv_schwartz_eq,
        fourier4D_coordDeriv μ _ p (by rw [coordDeriv_schwartz_eq]; exact hdiff _)
          (by rw [coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv μ h).integrable)
          (by rw [coordDeriv_schwartz_eq, coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv μ _).integrable),
        fourier4D_coordDeriv μ h p (hdiff h) h.integrable (by rw [coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv μ h).integrable)]
      have heta2 : etaDiag μ * etaDiag μ = 1 := by fin_cases μ <;> simp [etaDiag]
      rw [← mul_assoc]; congr 1; push_cast
      linear_combination ((etaDiag μ : ℂ) * (p μ : ℂ)) ^ 2 * Complex.I_sq -
        (p μ : ℂ) ^ 2 * (by exact_mod_cast heta2 : (etaDiag μ : ℂ) * (etaDiag μ : ℂ) = 1)
    have hsub : fourier4D (⇑(h - schwartzCoordDeriv μ (schwartzCoordDeriv μ h))) p =
        fourier4D h p - fourier4D (schwartzCoordDeriv μ (schwartzCoordDeriv μ h)) p := by
      unfold fourier4D; rw [← integral_sub (integrable_phase_mul_schwartz p h) (integrable_phase_mul_schwartz p _)]
      exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_sub])
    rw [hsub, h2]; push_cast; ring
  set g := schwartzSpatialDiffCLM f; set C := ∫ x : Momentum, ‖g x‖
  let f3 : TestFn4D := f - schwartzCoordDeriv 3 (schwartzCoordDeriv 3 f)
  let f2 : TestFn4D := f3 - schwartzCoordDeriv 2 (schwartzCoordDeriv 2 f3)
  have hfg : ((1 + q 0 ^ 2 : ℝ) : ℂ) * ((1 + q 1 ^ 2 : ℝ) : ℂ) * ((1 + q 2 ^ 2 : ℝ) : ℂ) * fourierOnShell hm f q =
      fourierOnShell hm g q := by
    have h1 := h1sq 1 f2 (onShellFourMom hm q); have h2 := h1sq 2 f3 (onShellFourMom hm q); have h3 := h1sq 3 f (onShellFourMom hm q)
    simp only [fourierOnShell, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three] at h1 h2 h3 ⊢
    change _ = fourier4D (⇑(f2 - schwartzCoordDeriv 1 (schwartzCoordDeriv 1 f2))) (onShellFourMom hm q)
    rw [h1, h2, h3]; ring
  have hnorm_g : ‖fourierOnShell hm g q‖ ≤ C :=
    (norm_integral_le_integral_norm _).trans (integral_mono (integrable_phase_mul_schwartz (onShellFourMom hm q) g).norm
      g.integrable.norm fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
  set A := (1 + q 0 ^ 2) * (1 + q 1 ^ 2) * (1 + q 2 ^ 2); have hA_pos : 0 < A := by positivity
  have hmul : A * ‖fourierOnShell hm f q‖ ≤ C := by
    have h1 := congr_arg norm hfg
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ 1 + q 0 ^ 2 by positivity),
      Real.norm_of_nonneg (show 0 ≤ 1 + q 1 ^ 2 by positivity), Real.norm_of_nonneg (show 0 ≤ 1 + q 2 ^ 2 by positivity)] at h1
    exact h1.le.trans hnorm_g
  have hω_le : omegaMass m q ≤ (m ^ 2 + 1) * A := by
    have h1 : omegaMass m q ≤ 1 + (m ^ 2 + q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) := by
      unfold omegaMass massShellEnergy; rw [Fin.sum_univ_three]
      nlinarith [Real.sq_sqrt (show 0 ≤ m ^ 2 + (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) by positivity),
        Real.sqrt_nonneg (m ^ 2 + (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2))]
    have h2 : 1 + q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 ≤ A := by
      dsimp only [A]; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2),
        mul_nonneg (sq_nonneg (q 0)) (sq_nonneg (q 1)), mul_nonneg (sq_nonneg (q 0)) (sq_nonneg (q 2)),
        mul_nonneg (sq_nonneg (q 1)) (sq_nonneg (q 2))]
    nlinarith [sq_nonneg m]
  rw [Fin.prod_univ_three]
  calc 2 * omegaMass m q * ‖fourierOnShell hm f q‖ ^ 2
      ≤ 2 * ((m ^ 2 + 1) * A) * (C / A) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hω_le (by norm_num))
          (pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀' hA_pos).mpr hmul) 2) (sq_nonneg _) (by positivity)
    _ = 2 * (m ^ 2 + 1) * C ^ 2 * ((1 + q 0 ^ 2)⁻¹ * (1 + q 1 ^ 2)⁻¹ * (1 + q 2 ^ 2)⁻¹) := by
        simp only [A]; field_simp [hA_pos.ne']

lemma integrable_prod_inv_one_add_sq_onShell {m : ℝ} (hm : 0 < m) :
    Integrable (fun q : Fin 3 → ℝ => ∏ i : Fin 3, (1 + q i ^ 2)⁻¹) (onShellMeasure m) := by
  have hv : Integrable (fun q : Fin 3 → ℝ => ∏ i : Fin 3, (1 + q i ^ 2)⁻¹) volume := by
    rw [volume_pi]; exact Integrable.fin_nat_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ))
      (f := fun _ x => (1 + x ^ 2)⁻¹) fun _ => integrable_inv_one_add_sq
  exact (hv.smul_measure ENNReal.ofReal_ne_top).mono_measure (lorentzInvMeasure_le_volume hm)

private lemma continuous_fourierOnShell_schwartz {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    Continuous (fourierOnShell hm f) :=
  continuous_of_dominated (bound := fun x : Momentum => ‖f x‖)
    (fun q => (integrable_phase_mul_schwartz (onShellFourMom hm q) f).aestronglyMeasurable)
    (fun q => ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
    f.integrable.norm (ae_of_all _ fun x => by
      have hdot : Continuous fun q : Fin 3 → ℝ => minkDot (onShellFourMom hm q) x := by
        unfold minkDot; simp only [onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three]
        exact ((((continuous_massShellEnergy m).mul continuous_const).sub ((continuous_apply 0).mul continuous_const)).sub
          ((continuous_apply 1).mul continuous_const)).sub ((continuous_apply 2).mul continuous_const)
      exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot))).mul continuous_const)

lemma memLp_uSpinor_mul_fourierOnShell {m : ℝ} (hm : 0 < m) (f : TestFn4D) (α : Fin 4) (s : Fin 2) :
    MemLp (fun q => star (uSpinor hm q s α) * fourierOnShell hm f q) 2 (onShellMeasure m) := by
  have hc : Continuous fun q => star (uSpinor hm q s α) * fourierOnShell hm f q :=
    (Complex.continuous_conj.comp (continuous_uSpinor hm s α)).mul (continuous_fourierOnShell_schwartz hm f)
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_
  refine ((integrable_prod_inv_one_add_sq_onShell hm).const_mul (2 * (m ^ 2 + 1) * (∫ x, ‖schwartzSpatialDiffCLM f x‖) ^ 2)).mono'
    (hc.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, norm_star]
  exact (mul_le_mul_of_nonneg_right (norm_sq_uSpinor_le hm q s α) (sq_nonneg _)).trans (omegaMass_mul_norm_sq_fourierOnShell_le hm f q)

lemma memLp_vSpinor_mul_fourierOnShell {m : ℝ} (hm : 0 < m) (f : TestFn4D) (α : Fin 4) (s : Fin 2) :
    MemLp (fun q => vSpinor hm q s α * fourierOnShell hm f q) 2 (onShellMeasure m) := by
  have hc : Continuous fun q => vSpinor hm q s α * fourierOnShell hm f q :=
    (continuous_vSpinor hm s α).mul (continuous_fourierOnShell_schwartz hm f)
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_
  refine ((integrable_prod_inv_one_add_sq_onShell hm).const_mul (2 * (m ^ 2 + 1) * (∫ x, ‖schwartzSpatialDiffCLM f x‖) ^ 2)).mono'
    (hc.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
  exact (mul_le_mul_of_nonneg_right (norm_sq_vSpinor_le hm q s α) (sq_nonneg _)).trans (omegaMass_mul_norm_sq_fourierOnShell_le hm f q)

/-- Bridge from Schwartz `TestFn4D` to `DiracTestFn4D hm`. -/
def schwartzToDiracTestFn {m : ℝ} (hm : 0 < m) (f : TestFn4D) : DiracTestFn4D hm where
  fn := f
  mem_u α s := memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f) α s
  mem_ubar β s := by
    have hpt : (fun q => uSpinorBar hm q s β * fourierOnShell hm f q) =
        fun q => ∑ γ : Fin 4, diracGamma 0 γ β * (star (uSpinor hm q s γ) * fourierOnShell hm f q) :=
      funext fun q => by unfold uSpinorBar; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun γ _ => by ring
    rw [hpt]; exact memLp_finsetSum Finset.univ fun γ _ => (memLp_uSpinor_mul_fourierOnShell hm f γ s).const_mul _
  mem_v α s := memLp_vSpinor_mul_fourierOnShell hm f α s
  mem_vbar β s := by
    have hpt : (fun q => star (vSpinorBar hm q s β) * fourierOnShell hm (conjFn f) q) =
        fun q => ∑ γ : Fin 4, star (diracGamma 0 γ β) * (vSpinor hm q s γ * fourierOnShell hm (conjTestFn f) q) :=
      funext fun q => by
        unfold vSpinorBar; rw [star_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun γ _ => by rw [star_mul, star_star, show conjFn (f : Momentum → ℂ) = conjTestFn f from rfl]; ring
    rw [hpt]; exact memLp_finsetSum Finset.univ fun γ _ => (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn f) γ s).const_mul _

/-- Exact Hilbert-space adjoint Dirac field `ψ_β†(g)` on `FermionicFockDom m`. -/
def diracDagField {m : ℝ} (hm : 0 < m) (β : Fin 4) (g : TestFn4D) : FermionicFockDom m →ₗ[ℂ] FermionicFockDom m :=
  bDag m (memLp_uSpinor_mul_fourierOnShell hm g β) + dOp m (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn g) β)

lemma diracDagField_eq_sum_diracBarField {m : ℝ} (hm : 0 < m) (β : Fin 4) (g : TestFn4D) (Φ : FermionicFockDom m) :
    diracDagField hm β g Φ = ∑ γ : Fin 4, diracGamma 0 γ β • diracBarField hm γ (schwartzToDiracTestFn hm g) Φ := by
  have hg0_sq (γ : Fin 4) : (diracGamma 0 * diracGamma 0) γ β = (1 : Matrix (Fin 4) (Fin 4) ℂ) γ β := by
    have h : diracGamma 0 * diracGamma 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma, block4, pauliSigma, pauliSigmaBar, etaDiag, Matrix.mul_apply, Fin.sum_univ_four]
    rw [h]
  have hg0_real (γ δ : Fin 4) : star (diracGamma 0 γ δ) = diracGamma 0 γ δ := by
    fin_cases γ <;> fin_cases δ <;> simp [diracGamma, block4, pauliSigma, pauliSigmaBar, etaDiag]
  have hu_lp : diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm g β) =
      ∑ γ : Fin 4, diracGamma 0 γ β • diracModeLp m false ((schwartzToDiracTestFn hm g).mem_ubar γ) := by
    apply Lp.ext
    filter_upwards [(memLp_diracSectorFn false (memLp_uSpinor_mul_fourierOnShell hm g β)).coeFn_toLp,
      lp_fin4_sum_coeFn (fun γ => diracGamma 0 γ β) (fun γ => diracModeLp m false ((schwartzToDiracTestFn hm g).mem_ubar γ)),
      ae_all_iff.mpr fun γ : Fin 4 => (memLp_diracSectorFn false ((schwartzToDiracTestFn hm g).mem_ubar γ)).coeFn_toLp] with x hL hR hγ
    rw [hR]; change (MemLp.toLp _ _) x = _; rw [hL]; simp_rw [diracModeLp, hγ]; unfold diracSectorFn; split_ifs
    · simp only [uSpinorBar, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      have h1 (δ : Fin 4) : ∑ γ : Fin 4, diracGamma 0 γ β * (star (uSpinor hm x.2.2 x.2.1 δ) * diracGamma 0 δ γ * fourierOnShell hm g x.2.2) =
          (diracGamma 0 * diracGamma 0) δ β * (star (uSpinor hm x.2.2 x.2.1 δ) * fourierOnShell hm g x.2.2) := by
        rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun γ _ => by ring
      have hsum : ∑ δ : Fin 4, ∑ γ : Fin 4, diracGamma 0 γ β * (star (uSpinor hm x.2.2 x.2.1 δ) * diracGamma 0 δ γ * fourierOnShell hm g x.2.2) =
          ∑ δ : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℂ) δ β * (star (uSpinor hm x.2.2 x.2.1 δ) * fourierOnShell hm g x.2.2) :=
        Finset.sum_congr rfl fun δ _ => (h1 δ).trans (by rw [hg0_sq δ])
      dsimp only [schwartzToDiracTestFn]
      rw [hsum, Finset.sum_eq_single β (fun δ _ hδ => by rw [Matrix.one_apply_ne hδ, zero_mul]) (fun h => absurd (Finset.mem_univ β) h),
        Matrix.one_apply_eq, one_mul]
    · exact (Finset.sum_eq_zero fun γ _ => mul_zero _).symm
  have hv_lp : diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn g) β) =
      ∑ γ : Fin 4, diracGamma 0 γ β • diracModeLp m true ((schwartzToDiracTestFn hm g).mem_vbar γ) := by
    apply Lp.ext
    filter_upwards [(memLp_diracSectorFn true (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn g) β)).coeFn_toLp,
      lp_fin4_sum_coeFn (fun γ => diracGamma 0 γ β) (fun γ => diracModeLp m true ((schwartzToDiracTestFn hm g).mem_vbar γ)),
      ae_all_iff.mpr fun γ : Fin 4 => (memLp_diracSectorFn true ((schwartzToDiracTestFn hm g).mem_vbar γ)).coeFn_toLp] with x hL hR hγ
    rw [hR]; change (MemLp.toLp _ _) x = _; rw [hL]; simp_rw [diracModeLp, hγ]; unfold diracSectorFn; split_ifs
    · simp only [vSpinorBar, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      have h1 (δ : Fin 4) : ∑ γ : Fin 4, diracGamma 0 γ β * (star (diracGamma 0 δ γ) * vSpinor hm x.2.2 x.2.1 δ * fourierOnShell hm (conjFn g) x.2.2) =
          (diracGamma 0 * diracGamma 0) δ β * (vSpinor hm x.2.2 x.2.1 δ * fourierOnShell hm (conjFn g) x.2.2) := by
        rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun γ _ => by rw [hg0_real δ γ]; ring
      have hsum : ∑ δ : Fin 4, ∑ γ : Fin 4, diracGamma 0 γ β * (star (diracGamma 0 δ γ) * vSpinor hm x.2.2 x.2.1 δ * fourierOnShell hm (conjFn g) x.2.2) =
          ∑ δ : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℂ) δ β * (vSpinor hm x.2.2 x.2.1 δ * fourierOnShell hm (conjFn g) x.2.2) :=
        Finset.sum_congr rfl fun δ _ => (h1 δ).trans (by rw [hg0_sq δ])
      dsimp only [schwartzToDiracTestFn]
      rw [hsum, Finset.sum_eq_single β (fun δ _ hδ => by rw [Matrix.one_apply_ne hδ, zero_mul]) (fun h => absurd (Finset.mem_univ β) h),
        Matrix.one_apply_eq, one_mul]; rfl
    · exact (Finset.sum_eq_zero fun γ _ => mul_zero _).symm
  simp only [diracDagField, diracBarField, LinearMap.add_apply, bDag, dOp, hu_lp, hv_lp,
    fermiCreate_finsetSum, fermiAnnihil_finsetSum, fermiCreate_smul, fermiAnnihil_smul, hg0_real]
  exact DFinsupp.ext fun k => by simp [Finset.sum_add_distrib, smul_add]

theorem diracField_adjoint {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) (Φ Χ : FermionicFockDom m) :
    fockInner (diracModeMeasure m) (diracField hm α (schwartzToDiracTestFn hm f) Φ) Χ =
      fockInner (diracModeMeasure m) Φ (diracDagField hm α (conjTestFn f) Χ) := by
  have hconj : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
  have h1 : fockInner (diracModeMeasure m) (bOp m ((schwartzToDiracTestFn hm f).mem_u α) Φ) Χ =
      fockInner (diracModeMeasure m) Φ (bDag m (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f) α) Χ) := by
    rw [← star_star (fockInner _ _ _), fockInner_conj_symm, ← fockInner_createOp_left, fockInner_conj_symm]; rfl
  have h2 : fockInner (diracModeMeasure m) (dDag m ((schwartzToDiracTestFn hm f).mem_v α) Φ) Χ =
      fockInner (diracModeMeasure m) Φ (dOp m (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn (conjTestFn f)) α) Χ) := by
    rw [hconj]; exact fockInner_createOp_left (diracModeMeasure m) false _ Φ Χ
  simp only [diracField, diracDagField, LinearMap.add_apply, fockInner_add_left, fockInner_add_right, h1, h2]

/-- Free massive Dirac field and Hilbert-adjoint operators on `fermionicFockDomain m`. -/
def diracDomainOp {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) : fermionicFockDomain m →ₗ[ℂ] fermionicFockDomain m :=
  (fermionicDomEquiv m).toLinearMap.comp ((diracField hm α (schwartzToDiracTestFn hm f)).comp (fermionicDomEquiv m).symm.toLinearMap)
def diracAdjDomainOp {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) : fermionicFockDomain m →ₗ[ℂ] fermionicFockDomain m :=
  (fermionicDomEquiv m).toLinearMap.comp ((diracDagField hm α f).comp (fermionicDomEquiv m).symm.toLinearMap)
lemma fermionicDomEquiv_symm_apply (m : ℝ) (Φ : FermionicFockDom m) :
    (fermionicDomEquiv m).symm (fermionicDomEquiv m Φ) = Φ := (fermionicDomEquiv m).symm_apply_apply Φ
lemma fermionicDomEquiv_zero (m : ℝ) : fermionicDomEquiv m 0 = 0 := Subtype.ext (map_zero (fermionicDomEmbed m))
lemma fermionicDomEquiv_add (m : ℝ) (Φ Ψ : FermionicFockDom m) :
    fermionicDomEquiv m (Φ + Ψ) = fermionicDomEquiv m Φ + fermionicDomEquiv m Ψ := Subtype.ext (map_add (fermionicDomEmbed m) Φ Ψ)
lemma fermionicFockDomain_coe_eq (m : ℝ) (ψ : fermionicFockDomain m) :
    (ψ : FermionicFockHilbert m) = fermionicDomEmbed m ((fermionicDomEquiv m).symm ψ) :=
  congr_arg Subtype.val ((fermionicDomEquiv m).apply_symm_apply ψ).symm
lemma fermionicDomEquiv_symm_vac (m : ℝ) :
    (fermionicDomEquiv m).symm ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ = diracVac m :=
  fermionicDomEmbed_injective m (fermionicFockDomain_coe_eq m ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩).symm

theorem diracDomainOp_adj {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) (ψ χ : fermionicFockDomain m) :
    ⟪(diracDomainOp hm α f ψ : FermionicFockHilbert m), (χ : FermionicFockHilbert m)⟫_ℂ =
      ⟪(ψ : FermionicFockHilbert m), (diracAdjDomainOp hm α (conjTestFn f) χ : FermionicFockHilbert m)⟫_ℂ :=
  calc ⟪(diracDomainOp hm α f ψ : FermionicFockHilbert m), (χ : FermionicFockHilbert m)⟫_ℂ
      = ⟪fermionicDomEmbed m (diracField hm α (schwartzToDiracTestFn hm f) ((fermionicDomEquiv m).symm ψ)),
          fermionicDomEmbed m ((fermionicDomEquiv m).symm χ)⟫_ℂ :=
        congr_arg₂ (inner ℂ) rfl (fermionicFockDomain_coe_eq m χ)
    _ = fockInner (diracModeMeasure m) (diracField hm α (schwartzToDiracTestFn hm f) ((fermionicDomEquiv m).symm ψ))
          ((fermionicDomEquiv m).symm χ) := fermionicDomEmbed_inner m _ _
    _ = fockInner (diracModeMeasure m) ((fermionicDomEquiv m).symm ψ)
          (diracDagField hm α (conjTestFn f) ((fermionicDomEquiv m).symm χ)) := diracField_adjoint hm α f _ _
    _ = ⟪fermionicDomEmbed m ((fermionicDomEquiv m).symm ψ),
          fermionicDomEmbed m (diracDagField hm α (conjTestFn f) ((fermionicDomEquiv m).symm χ))⟫_ℂ :=
        (fermionicDomEmbed_inner m _ _).symm
    _ = ⟪(ψ : FermionicFockHilbert m), (diracAdjDomainOp hm α (conjTestFn f) χ : FermionicFockHilbert m)⟫_ℂ :=
        congr_arg₂ (inner ℂ) (fermionicFockDomain_coe_eq m ψ).symm rfl

/-! ### Section 3: Full Schwartz Spacelike Anticommutativity -/

/-- Directional derivative preserves `SpacelikeSeparated` for all Schwartz test functions. -/
theorem spacelikeSeparated_coordDeriv (μ : Fin 4) {f g : TestFn4D} (hsep : SpacelikeSeparated f g) :
    SpacelikeSeparated (schwartzCoordDeriv μ f) g := by
  intro x y hfx hgy; by_contra hnot
  have hnn : 0 ≤ minkNormSq (x - y) := not_lt.mp hnot
  have hf_zero : ∀ z : Momentum, 0 ≤ minkNormSq (z - y) → f z = 0 := fun z hz => by
    by_contra hfz; exact not_lt.mpr hz (hsep z y hfz hgy)
  have hderiv_zero : ∀ w : Momentum, (∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, 0 ≤ minkNormSq (x + t • w - y)) →
      fderiv ℝ f x w = 0 := fun w ⟨δ, hδ, hw⟩ => by
    have hpath : HasDerivAt (fun t : ℝ => x + t • w) w 0 :=
      hasDerivAt_pi.mpr fun ν => by simpa [one_smul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (w ν)).const_add (x ν)
    have hcomp : HasDerivAt (fun t : ℝ => f (x + t • w)) (fderiv ℝ f x w) 0 := by
      have h1 := (f.hasFDerivAt (x + (0 : ℝ) • w)).comp_hasDerivAt 0 hpath
      rw [zero_smul, add_zero] at h1; exact h1
    have hev : (fun t : ℝ => f (x + t • w)) =ᶠ[𝓝[Set.Ioi 0] 0] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun t ht => hf_zero (x + t • w) (hw t ht)
    have h0 : HasDerivWithinAt (fun t : ℝ => f (x + t • w)) 0 (Set.Ioi 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Ioi 0) (0 : ℂ)).congr_of_eventuallyEq hev (by simpa using hf_zero x hnn)
    exact (hcomp.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans (h0.derivWithin (uniqueDiffWithinAt_Ioi 0))
  have hcone_ext (P : Momentum → ℝ) (hPc : Continuous P) (w0 u : Momentum) (hw0 : 0 < P w0)
      (hP0 : ∀ w, 0 < P w → fderiv ℝ f x w = 0) : fderiv ℝ f x u = 0 := by
    have hc : Continuous fun s : ℝ => P (w0 + s • u) := hPc.comp (continuous_const.add (continuous_id.smul continuous_const))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ((hc.continuousAt (x := (0 : ℝ))).eventually (Ioi_mem_nhds (by simpa using hw0)))
    have h1 := hP0 (w0 + (δ / 2) • u) (hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith))
    rw [map_add, hP0 w0 hw0, zero_add, map_smul] at h1
    exact (smul_eq_zero.mp h1).resolve_left (half_pos hδ).ne'
  have hf_all (u : Momentum) : fderiv ℝ f x u = 0 := by
    let ξ : Momentum := x - y; let e0 : Momentum := Pi.single 0 (1 : ℝ)
    by_cases hpos : 0 < minkNormSq ξ
    · have hc : Continuous fun t : ℝ => minkNormSq (ξ + t • u) := by unfold minkNormSq minkDot; fun_prop
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ((hc.continuousAt (x := (0 : ℝ))).eventually (Ioi_mem_nhds (by simpa using hpos)))
      exact hderiv_zero u ⟨δ, hδ, fun t ht => by
        rw [show x + t • u - y = ξ + t • u by dsimp [ξ]; abel]
        exact (hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2)).le⟩
    · have hzero : minkNormSq ξ = 0 := le_antisymm (not_lt.mp hpos) hnn
      by_cases hξ0 : ξ = 0
      · exact hcone_ext minkNormSq (by unfold minkNormSq minkDot; fun_prop) e0 u (by simp [minkNormSq_eq, e0]) fun w hw =>
          hderiv_zero w ⟨1, zero_lt_one, fun t ht => by
            have hsub : x + t • w - y = t • w := by rw [show x + t • w - y = ξ + t • w by dsimp [ξ]; abel, hξ0, zero_add]
            rw [hsub, minkNormSq_eq]; simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
            rw [minkNormSq_eq] at hw; nlinarith [sq_pos_of_pos ht.1]⟩
      · have hξ0_ne : ξ 0 ≠ 0 := fun h0 => hξ0 (funext fun ν => by
          rw [minkNormSq_eq, h0, zero_pow two_ne_zero, zero_sub] at hzero
          fin_cases ν
          · exact h0
          · change ξ 1 = 0; nlinarith [sq_nonneg (ξ 1), sq_nonneg (ξ 2), sq_nonneg (ξ 3)]
          · change ξ 2 = 0; nlinarith [sq_nonneg (ξ 1), sq_nonneg (ξ 2), sq_nonneg (ξ 3)]
          · change ξ 3 = 0; nlinarith [sq_nonneg (ξ 1), sq_nonneg (ξ 2), sq_nonneg (ξ 3)])
        exact hcone_ext (minkDot ξ) (by unfold minkDot; fun_prop) ((ξ 0) • e0) u
          (by rw [show minkDot ξ ((ξ 0) • e0) = ξ 0 ^ 2 by simp [minkDot, e0, sq]]; exact sq_pos_of_ne_zero hξ0_ne)
          fun w hw => by
            have hlin : Continuous fun t : ℝ => 2 * minkDot ξ w + t * minkNormSq w := by fun_prop
            obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
              ((hlin.continuousAt (x := (0 : ℝ))).eventually (Ioi_mem_nhds (by simpa only [zero_mul, add_zero] using mul_pos two_pos hw)))
            refine hderiv_zero w ⟨δ, hδ, fun t ht => ?_⟩
            have hsub : x + t • w - y = ξ + t • w := by dsimp [ξ]; abel
            have hexp : minkNormSq (ξ + t • w) = t * (2 * minkDot ξ w + t * minkNormSq w) := by
              have hz := hzero; rw [minkNormSq_eq] at hz
              rw [minkNormSq_eq, minkNormSq_eq, minkDot]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
            rw [hsub, hexp]; exact mul_nonneg ht.1.le (hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2)).le
  exact hfx (by unfold schwartzCoordDeriv; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; exact hf_all _)

private lemma diracField_spacelike_anticomm_bar_schwartz {m : ℝ} (hm : 0 < m) (α γ : Fin 4)
    (f g : TestFn4D) (hsep : SpacelikeSeparated f g) (Φ : FermionicFockDom m) :
    diracField hm α (schwartzToDiracTestFn hm f) (diracBarField hm γ (schwartzToDiracTestFn hm g) Φ) +
      diracBarField hm γ (schwartzToDiracTestFn hm g) (diracField hm α (schwartzToDiracTestFn hm f) Φ) = 0 :=
  diracField_spacelike_anticomm_zero hm α γ (schwartzToDiracTestFn hm f) (schwartzToDiracTestFn hm g)
    f.integrable (fun μ x t => ((f.hasFDerivAt _).comp_hasDerivAt t (hasDerivAt_update_coord_d x μ t)).differentiableAt)
    (fun μ => by dsimp only [schwartzToDiracTestFn]; rw [coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv μ f).integrable)
    (freeScalarW2_spacelike_comm_zero_schwartz hm hsep)
    (fun μ => by dsimp only [schwartzToDiracTestFn]; rw [coordDeriv_schwartz_eq]; exact freeScalarW2_spacelike_comm_zero_schwartz hm (spacelikeSeparated_coordDeriv μ hsep))
    ((memLp_fourierOnShell_schwartz hm (conjTestFn f)).star.integrable_mul (memLp_fourierOnShell_schwartz hm g))
    ((memLp_fourierOnShell_schwartz hm (conjTestFn g)).star.integrable_mul (memLp_fourierOnShell_schwartz hm f))
    (fun μ => by dsimp only [schwartzToDiracTestFn]; rw [coordDeriv_schwartz_eq]; exact (memLp_fourierOnShell_schwartz hm (conjTestFn (schwartzCoordDeriv μ f))).star.integrable_mul (memLp_fourierOnShell_schwartz hm g))
    (fun μ => by dsimp only [schwartzToDiracTestFn]; rw [coordDeriv_schwartz_eq]; exact (memLp_fourierOnShell_schwartz hm (conjTestFn g)).star.integrable_mul (memLp_fourierOnShell_schwartz hm (schwartzCoordDeriv μ f)))
    Φ

private lemma diracField_spacelike_anticomm_dag_schwartz {m : ℝ} (hm : 0 < m) (α β : Fin 4)
    (f g : TestFn4D) (hsep : SpacelikeSeparated f g) (Φ : FermionicFockDom m) :
    diracField hm α (schwartzToDiracTestFn hm f) (diracDagField hm β g Φ) +
      diracDagField hm β g (diracField hm α (schwartzToDiracTestFn hm f) Φ) = 0 := by
  let A := diracField hm α (schwartzToDiracTestFn hm f)
  let B (γ : Fin 4) := diracBarField hm γ (schwartzToDiracTestFn hm g)
  have h1 : diracDagField hm β g Φ = ∑ γ : Fin 4, diracGamma 0 γ β • B γ Φ :=
    diracDagField_eq_sum_diracBarField hm β g Φ
  have h2 : diracDagField hm β g (A Φ) = ∑ γ : Fin 4, diracGamma 0 γ β • B γ (A Φ) :=
    diracDagField_eq_sum_diracBarField hm β g (A Φ)
  change A (diracDagField hm β g Φ) + diracDagField hm β g (A Φ) = 0
  rw [h1, h2, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun γ _ => ?_
  rw [map_smul]
  have hterm : A (B γ Φ) + B γ (A Φ) = 0 := diracField_spacelike_anticomm_bar_schwartz hm α γ f g hsep Φ
  exact DFinsupp.ext fun k => by
    have hk := congr_arg (fun Ψ : FermionicFockDom m => Ψ k) hterm
    simp only [DFinsupp.add_apply, DFinsupp.smul_apply, DFinsupp.zero_apply] at hk ⊢
    rw [← smul_add, hk, smul_zero]

/-- **Full-Generality Schwartz Spacelike Operator Anticommutativity** on `fermionicFockDomain m`. -/
theorem diracDomainOp_spacelike_anticomm {m : ℝ} (hm : 0 < m) (α β : Fin 4) (f g : TestFn4D)
    (hsep : SpacelikeSeparated f g) (ψ : fermionicFockDomain m) :
    diracDomainOp hm α f (diracAdjDomainOp hm β g ψ) +
      diracAdjDomainOp hm β g (diracDomainOp hm α f ψ) = 0 :=
  calc diracDomainOp hm α f (diracAdjDomainOp hm β g ψ) +
          diracAdjDomainOp hm β g (diracDomainOp hm α f ψ)
      = fermionicDomEquiv m (diracField hm α (schwartzToDiracTestFn hm f) (diracDagField hm β g ((fermionicDomEquiv m).symm ψ))) +
          fermionicDomEquiv m (diracDagField hm β g (diracField hm α (schwartzToDiracTestFn hm f) ((fermionicDomEquiv m).symm ψ))) :=
        congr_arg₂ (· + ·)
          (congr_arg (fun Φ => fermionicDomEquiv m (diracField hm α (schwartzToDiracTestFn hm f) Φ))
            (fermionicDomEquiv_symm_apply m _))
          (congr_arg (fun Φ => fermionicDomEquiv m (diracDagField hm β g Φ))
            (fermionicDomEquiv_symm_apply m _))
    _ = fermionicDomEquiv m (diracField hm α (schwartzToDiracTestFn hm f) (diracDagField hm β g ((fermionicDomEquiv m).symm ψ)) +
          diracDagField hm β g (diracField hm α (schwartzToDiracTestFn hm f) ((fermionicDomEquiv m).symm ψ))) :=
        (fermionicDomEquiv_add m _ _).symm
    _ = 0 := (congr_arg (fermionicDomEquiv m)
        (diracField_spacelike_anticomm_dag_schwartz hm α β f g hsep ((fermionicDomEquiv m).symm ψ))).trans
        (fermionicDomEquiv_zero m)

end
end EverythingIsALie.Spacetime.Wightman
