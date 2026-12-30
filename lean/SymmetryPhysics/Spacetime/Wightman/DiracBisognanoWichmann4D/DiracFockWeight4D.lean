/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracFockRapidity4D
import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.FockSectorWeight4D

/-!
# Sectorwise & Full-Fock Dirac Spectral Multiplication Operators

Constructs general permutation-invariant real spectral multiplication operators
`diracSectorWeightOp` on `SectorLp (diracModeMeasure m) false n` and their Hilbert direct sum
`diracFockWeightOp` on `FermionicFockHilbert m`, proving exact symmetry, nonnegativity,
injectivity, self-adjointness, and closed graph (both for `M` and `J · M`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Sectorwise Real Spectral Multiplication on `SectorLp false n` -/

/-- General sectorwise multiplication domain for a real weight `w` on `SectorLp false n`. -/
def diracSectorWeightDomain {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ) :
    Submodule ℂ (SectorLp (diracModeMeasure m) false n) where
  carrier := { f | ∀ bs : Fin n → Bool × Fin 2,
    MemLp (fun ξ : E3N n => (w ξ : ℂ) * diracRapidityFourierN hm n f.1 bs ξ) 2 volume }
  zero_mem' bs := (MemLp.zero (p := 2) (μ := (volume : Measure (E3N n)))).ae_eq (by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (E3N n))] with ξ hξ
    change (0 : ℂ) = (w ξ : ℂ) * (diracRapidityFourierN hm n (0 : Lp ℂ 2 _) bs) ξ
    rw [map_zero, PiLp.zero_apply, hξ]; simp)
  add_mem' {f g} hf hg bs := ((hf bs).add (hg bs)).ae_eq (by
    filter_upwards [Lp.coeFn_add (diracRapidityFourierN hm n f.1 bs) (diracRapidityFourierN hm n g.1 bs)] with ξ hξ
    change (w ξ : ℂ) * diracRapidityFourierN hm n f.1 bs ξ + (w ξ : ℂ) * diracRapidityFourierN hm n g.1 bs ξ =
      (w ξ : ℂ) * diracRapidityFourierN hm n (f.1 + g.1) bs ξ
    rw [map_add, PiLp.add_apply, hξ, Pi.add_apply, mul_add])
  smul_mem' c {f} hf bs := ((hf bs).const_mul c).ae_eq (by
    filter_upwards [Lp.coeFn_smul c (diracRapidityFourierN hm n f.1 bs)] with ξ hξ
    change c * ((w ξ : ℂ) * diracRapidityFourierN hm n f.1 bs ξ) =
      (w ξ : ℂ) * diracRapidityFourierN hm n (c • f.1) bs ξ
    rw [map_smul, PiLp.smul_apply, hξ, Pi.smul_apply, smul_eq_mul]; ring)

private lemma diracSectorWeightOp_mem_sector {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    (f : diracSectorWeightDomain hm n w) :
    (diracRapidityFourierN hm n).symm (WithLp.toLp 2 fun bs => (f.2 bs).toLp _) ∈
      SectorLp (diracModeMeasure m) false n := fun σ => by
  apply (diracRapidityFourierN hm n).injective
  rw [map_smul, LinearIsometryEquiv.apply_symm_apply]
  ext bs : 1; apply Lp.ext
  have hsymm (bs' : Fin n → Bool × Fin 2) :
      (diracRapidityFourierN hm n ((diracRapidityFourierN hm n).symm (WithLp.toLp 2 fun b => (f.2 b).toLp _)) bs' : E3N n → ℂ) =ᵐ[volume]
        fun ξ => (w ξ : ℂ) * diracRapidityFourierN hm n f.1.1 bs' ξ := by
    rw [LinearIsometryEquiv.apply_symm_apply]; exact (f.2 bs').coeFn_toLp
  filter_upwards [diracRapidityFourierN_perm hm n σ ((diracRapidityFourierN hm n).symm (WithLp.toLp 2 fun b => (f.2 b).toLp _)) bs,
    (permE3N n σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp (hsymm (bs ∘ σ)),
    Lp.coeFn_smul (permSign false σ) ((f.2 bs).toLp _), (f.2 bs).coeFn_toLp,
    diracRapidityFourierN_perm hm n σ f.1.1 bs,
    Lp.ext_iff.mp (congr_arg (fun g => diracRapidityFourierN hm n g bs) (f.1.2 σ)),
    Lp.coeFn_smul (permSign false σ) (diracRapidityFourierN hm n f.1.1 bs)] with ξ h1 h2 h3 h4 h5 h6 h7
  simp only [Function.comp_apply] at h2
  change _ = (permSign false σ • (WithLp.toLp 2 fun b => (f.2 b).toLp _) : PiLp 2 _) bs ξ
  rw [PiLp.smul_apply, h1, h2, h3, Pi.smul_apply, h4, hw_perm σ ξ, ← h5, h6, map_smul, PiLp.smul_apply, h7, Pi.smul_apply]
  simp only [smul_eq_mul]; ring

private def diracSectorWeightOpFun {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    (f : diracSectorWeightDomain hm n w) : SectorLp (diracModeMeasure m) false n :=
  ⟨(diracRapidityFourierN hm n).symm (WithLp.toLp 2 fun bs => (f.2 bs).toLp _),
    diracSectorWeightOp_mem_sector hm n w hw_perm f⟩

private lemma diracRapidityFourierN_sectorWeightOpFun {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    (f : diracSectorWeightDomain hm n w) :
    diracRapidityFourierN hm n (diracSectorWeightOpFun hm n w hw_perm f).1 =
      WithLp.toLp 2 fun bs => (f.2 bs).toLp _ :=
  LinearIsometryEquiv.apply_symm_apply _ _

private lemma diracSectorWeightOpFun_add {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    (f g : diracSectorWeightDomain hm n w) :
    diracSectorWeightOpFun hm n w hw_perm (f + g) =
      diracSectorWeightOpFun hm n w hw_perm f + diracSectorWeightOpFun hm n w hw_perm g :=
  Subtype.ext ((diracRapidityFourierN hm n).injective (by
    rw [diracRapidityFourierN_sectorWeightOpFun, (SectorLp (diracModeMeasure m) false n).coe_add, map_add,
      diracRapidityFourierN_sectorWeightOpFun, diracRapidityFourierN_sectorWeightOpFun]
    ext bs : 1; apply Lp.ext
    filter_upwards [((f + g).2 bs).coeFn_toLp, Lp.coeFn_add ((f.2 bs).toLp _) ((g.2 bs).toLp _),
      (f.2 bs).coeFn_toLp, (g.2 bs).coeFn_toLp,
      Lp.coeFn_add (diracRapidityFourierN hm n f.1.1 bs) (diracRapidityFourierN hm n g.1.1 bs)] with ξ h1 h2 h3 h4 h5
    change ((f + g).2 bs).toLp _ ξ = ((f.2 bs).toLp _ + (g.2 bs).toLp _) ξ
    rw [h1, h2, Pi.add_apply, h3, h4]
    change (w ξ : ℂ) * diracRapidityFourierN hm n (f.1.1 + g.1.1) bs ξ = _
    rw [map_add, PiLp.add_apply, h5, Pi.add_apply, mul_add]))

private lemma diracSectorWeightOpFun_smul {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    (c : ℂ) (f : diracSectorWeightDomain hm n w) :
    diracSectorWeightOpFun hm n w hw_perm (c • f) =
      c • diracSectorWeightOpFun hm n w hw_perm f :=
  Subtype.ext ((diracRapidityFourierN hm n).injective (by
    rw [diracRapidityFourierN_sectorWeightOpFun, (SectorLp (diracModeMeasure m) false n).coe_smul, map_smul,
      diracRapidityFourierN_sectorWeightOpFun]
    ext bs : 1; apply Lp.ext
    filter_upwards [((c • f).2 bs).coeFn_toLp, Lp.coeFn_smul c ((f.2 bs).toLp _), (f.2 bs).coeFn_toLp,
      Lp.coeFn_smul c (diracRapidityFourierN hm n f.1.1 bs)] with ξ h1 h2 h3 h4
    change ((c • f).2 bs).toLp _ ξ = (c • (f.2 bs).toLp _) ξ
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    change (w ξ : ℂ) * diracRapidityFourierN hm n (c • f.1.1) bs ξ = _
    rw [map_smul, PiLp.smul_apply, h4, Pi.smul_apply, smul_eq_mul]; ring))

/-- General sectorwise multiplication operator on `diracSectorWeightDomain hm n w`. -/
def diracSectorWeightOp {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ) :
    diracSectorWeightDomain hm n w →ₗ[ℂ] SectorLp (diracModeMeasure m) false n where
  toFun := diracSectorWeightOpFun hm n w hw_perm
  map_add' := diracSectorWeightOpFun_add hm n w hw_perm
  map_smul' := diracSectorWeightOpFun_smul hm n w hw_perm

lemma diracRapidityFourierN_sectorWeightOp {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    (f : diracSectorWeightDomain hm n w) (bs : Fin n → Bool × Fin 2) :
    (diracRapidityFourierN hm n (diracSectorWeightOp hm n w hw_perm f).1 bs : E3N n → ℂ) =ᵐ[volume]
      fun ξ => (w ξ : ℂ) * diracRapidityFourierN hm n f.1.1 bs ξ := by
  change (diracRapidityFourierN hm n ((diracRapidityFourierN hm n).symm (WithLp.toLp 2 fun b => (f.2 b).toLp _)) bs : E3N n → ℂ) =ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]; exact (f.2 bs).coeFn_toLp

lemma diracSectorWeightOp_inner {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    (f : diracSectorWeightDomain hm n w) (g : SectorLp (diracModeMeasure m) false n) :
    ⟪diracSectorWeightOp hm n w hw_perm f, g⟫_ℂ =
      ∑ bs : Fin n → Bool × Fin 2, ∫ ξ : E3N n,
        (w ξ : ℂ) * star (diracRapidityFourierN hm n f.1.1 bs ξ) * diracRapidityFourierN hm n g.1 bs ξ := by
  change ⟪(diracSectorWeightOp hm n w hw_perm f).1, g.1⟫_ℂ = _
  rw [← (diracRapidityFourierN hm n).inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun bs _ => ?_
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [diracRapidityFourierN_sectorWeightOp hm n w hw_perm f bs] with ξ hξ
  rw [hξ, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def]; ring

lemma diracSectorWeightOp_symm {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    (f g : diracSectorWeightDomain hm n w) :
    ⟪diracSectorWeightOp hm n w hw_perm f, g.1⟫_ℂ = ⟪f.1, diracSectorWeightOp hm n w hw_perm g⟫_ℂ := by
  rw [diracSectorWeightOp_inner, ← inner_conj_symm, diracSectorWeightOp_inner, map_sum]
  refine Finset.sum_congr rfl fun bs _ => ?_
  rw [← integral_conj]; refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only; rw [map_mul, map_mul, Complex.conj_ofReal, Complex.star_def, starRingEnd_self_apply]; ring

lemma diracSectorWeightOp_nonneg {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_pos : ∀ ξ, 0 < w ξ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    (f : diracSectorWeightDomain hm n w) :
    0 ≤ (⟪f.1, diracSectorWeightOp hm n w hw_perm f⟫_ℂ).re := by
  rw [← diracSectorWeightOp_symm hm n w hw_perm f f, diracSectorWeightOp_inner, Complex.re_sum]
  refine Finset.sum_nonneg fun bs _ => ?_
  have hint : Integrable (fun ξ : E3N n =>
      (w ξ : ℂ) * star (diracRapidityFourierN hm n f.1.1 bs ξ) * diracRapidityFourierN hm n f.1.1 bs ξ) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (diracRapidityFourierN hm n (diracSectorWeightOp hm n w hw_perm f).1 bs)
      (diracRapidityFourierN hm n f.1.1 bs)).congr (by
      filter_upwards [diracRapidityFourierN_sectorWeightOp hm n w hw_perm f bs] with ξ hξ
      rw [hξ, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def]; ring)
  change 0 ≤ Complex.reCLM (∫ ξ : E3N n, _)
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_nonneg_of_ae (ae_of_all _ fun ξ => ?_)
  change 0 ≤ ((w ξ : ℂ) * star (diracRapidityFourierN hm n f.1.1 bs ξ) * diracRapidityFourierN hm n f.1.1 bs ξ).re
  rw [mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  exact mul_nonneg (hw_pos ξ).le (sq_nonneg _)

lemma diracSectorWeightOp_injective {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_pos : ∀ ξ, 0 < w ξ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ) :
    Function.Injective (diracSectorWeightOp hm n w hw_perm) := fun f g h => by
  refine Subtype.ext (Subtype.ext ((diracRapidityFourierN hm n).injective (by
    ext bs : 1; apply Lp.ext
    filter_upwards [diracRapidityFourierN_sectorWeightOp hm n w hw_perm f bs,
      diracRapidityFourierN_sectorWeightOp hm n w hw_perm g bs] with ξ hf hg
    have heq : (w ξ : ℂ) * diracRapidityFourierN hm n f.1.1 bs ξ =
        (w ξ : ℂ) * diracRapidityFourierN hm n g.1.1 bs ξ := by rw [← hf, ← hg, h]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hw_pos ξ).ne') heq)))

private lemma diracSectorWeight_ball_memLp {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_cont : Continuous w) (y z : SectorLp (diracModeMeasure m) false n) (R : ℕ) (b : Fin n → Bool × Fin 2) :
    MemLp ((Metric.closedBall (0 : E3N n) R).indicator fun ξ =>
      (w ξ : ℂ) * diracRapidityFourierN hm n y.1 b ξ - diracRapidityFourierN hm n z.1 b ξ) 2 volume := by
  have hS_meas : MeasurableSet (Metric.closedBall (0 : E3N n) R) := measurableSet_closedBall
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3N n) R).exists_bound_of_continuousOn hw_cont.continuousOn
  have hC_nn : 0 ≤ C := (norm_nonneg (w 0)).trans (hC 0 (Metric.mem_closedBall_self (Nat.cast_nonneg R)))
  have h1 : MemLp ((Metric.closedBall (0 : E3N n) R).indicator fun ξ =>
      (w ξ : ℂ) * diracRapidityFourierN hm n y.1 b ξ) 2 volume :=
    ((Lp.memLp (diracRapidityFourierN hm n y.1 b)).norm.const_mul C).mono'
      (((Complex.continuous_ofReal.comp hw_cont).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)).indicator hS_meas)
      (ae_of_all _ fun ξ => by
        by_cases hξ : ξ ∈ Metric.closedBall (0 : E3N n) R
        · rw [Set.indicator_of_mem hξ, norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right (hC ξ hξ) (norm_nonneg _)
        · rw [Set.indicator_of_notMem hξ, norm_zero]; exact mul_nonneg hC_nn (norm_nonneg _))
  exact (h1.sub ((Lp.memLp (diracRapidityFourierN hm n z.1 b)).indicator hS_meas)).ae_eq
    (ae_of_all _ fun ξ => by by_cases hξ : ξ ∈ Metric.closedBall (0 : E3N n) R <;> simp [hξ])

private lemma diracSectorWeight_ball_mem_sector {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_cont : Continuous w)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    (y z : SectorLp (diracModeMeasure m) false n) (R : ℕ) :
    (diracRapidityFourierN hm n).symm
      (WithLp.toLp 2 fun b => (diracSectorWeight_ball_memLp hm n w hw_cont y z R b).toLp _) ∈
      SectorLp (diracModeMeasure m) false n := fun σ => by
  have hdiff_mem := diracSectorWeight_ball_memLp hm n w hw_cont y z R
  have hS_perm (ξ : E3N n) : permE3N n σ ξ ∈ Metric.closedBall (0 : E3N n) R ↔ ξ ∈ Metric.closedBall (0 : E3N n) R := by
    simp [Metric.mem_closedBall, dist_zero_right, (permE3N n σ).norm_map]
  let vLp : PiLp 2 (fun _ : Fin n → Bool × Fin 2 => Lp ℂ 2 (volume : Measure (E3N n))) :=
    WithLp.toLp 2 fun b => (hdiff_mem b).toLp _
  let u0 : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n) := (diracRapidityFourierN hm n).symm vLp
  have hu0_f : diracRapidityFourierN hm n u0 = vLp := LinearIsometryEquiv.apply_symm_apply _ _
  apply (diracRapidityFourierN hm n).injective; rw [map_smul, hu0_f]
  ext b : 1; apply Lp.ext
  filter_upwards [diracRapidityFourierN_perm hm n σ u0 b,
    (permE3N n σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp (hdiff_mem (b ∘ σ)).coeFn_toLp,
    Lp.coeFn_smul (permSign false σ) (vLp b), (hdiff_mem b).coeFn_toLp,
    diracRapidityFourierN_perm hm n σ y.1 b,
    Lp.ext_iff.mp (congr_arg (fun g => diracRapidityFourierN hm n g b) (y.2 σ)),
    Lp.coeFn_smul (permSign false σ) (diracRapidityFourierN hm n y.1 b),
    diracRapidityFourierN_perm hm n σ z.1 b,
    Lp.ext_iff.mp (congr_arg (fun g => diracRapidityFourierN hm n g b) (z.2 σ)),
    Lp.coeFn_smul (permSign false σ) (diracRapidityFourierN hm n z.1 b)] with ξ h1 h2 h3 h4 hy1 hy2 hy3 hz1 hz2 hz3
  simp only [Function.comp_apply] at h2
  have hy_eq : diracRapidityFourierN hm n y.1 (b ∘ σ) (permE3N n σ ξ) =
      permSign false σ * diracRapidityFourierN hm n y.1 b ξ := by
    rw [← hy1, hy2, map_smul, PiLp.smul_apply, hy3, Pi.smul_apply, smul_eq_mul]
  have hz_eq : diracRapidityFourierN hm n z.1 (b ∘ σ) (permE3N n σ ξ) =
      permSign false σ * diracRapidityFourierN hm n z.1 b ξ := by
    rw [← hz1, hz2, map_smul, PiLp.smul_apply, hz3, Pi.smul_apply, smul_eq_mul]
  have h2' : vLp (b ∘ σ) (permE3N n σ ξ) = _ := h2
  have h4' : vLp b ξ = _ := h4
  rw [PiLp.smul_apply, h1, hu0_f, h2', h3, Pi.smul_apply, h4', smul_eq_mul]
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E3N n) R
  · rw [Set.indicator_of_mem ((hS_perm ξ).mpr hξ), Set.indicator_of_mem hξ]
    have hring (w1 w2 y1 y2 z1 z2 s : ℂ) (hw : w1 = w2) (hy : y1 = s * y2) (hz : z1 = s * z2) :
        w1 * y1 - z1 = s * (w2 * y2 - z2) := by rw [hw, hy, hz]; ring
    exact hring _ _ _ _ _ _ _ (congr_arg Complex.ofReal (hw_perm σ ξ)) hy_eq hz_eq
  · rw [Set.indicator_of_notMem (mt (hS_perm ξ).mp hξ), Set.indicator_of_notMem hξ, mul_zero]

private lemma diracSectorWeight_ball_exists {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_cont : Continuous w)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    (y z : SectorLp (diracModeMeasure m) false n) (R : ℕ) :
    ∃ u : diracSectorWeightDomain hm n w, ∀ b : Fin n → Bool × Fin 2,
      (diracRapidityFourierN hm n u.1.1 b : E3N n → ℂ) =ᵐ[volume]
        (Metric.closedBall (0 : E3N n) R).indicator fun ξ =>
          (w ξ : ℂ) * diracRapidityFourierN hm n y.1 b ξ - diracRapidityFourierN hm n z.1 b ξ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3N n) R).exists_bound_of_continuousOn hw_cont.continuousOn
  have hdiff_mem := diracSectorWeight_ball_memLp hm n w hw_cont y z R
  let vLp : PiLp 2 (fun _ : Fin n → Bool × Fin 2 => Lp ℂ 2 (volume : Measure (E3N n))) :=
    WithLp.toLp 2 fun b => (hdiff_mem b).toLp _
  let u0 : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n) := (diracRapidityFourierN hm n).symm vLp
  have hu0_f : diracRapidityFourierN hm n u0 = vLp := LinearIsometryEquiv.apply_symm_apply _ _
  have hu0_sec : u0 ∈ SectorLp (diracModeMeasure m) false n :=
    diracSectorWeight_ball_mem_sector hm n w hw_cont hw_perm y z R
  have hu_dom : (⟨u0, hu0_sec⟩ : SectorLp (diracModeMeasure m) false n) ∈ diracSectorWeightDomain hm n w := fun b => by
    change MemLp (fun ξ : E3N n => (w ξ : ℂ) * diracRapidityFourierN hm n u0 b ξ) 2 volume
    rw [hu0_f]
    exact ((Lp.memLp (vLp b)).norm.const_mul C).mono'
      ((Complex.continuous_ofReal.comp hw_cont).aestronglyMeasurable.mul (Lp.aestronglyMeasurable (vLp b)))
      ((hdiff_mem b).coeFn_toLp.mono fun ξ hξ => by
        by_cases hS : ξ ∈ Metric.closedBall (0 : E3N n) R
        · rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (hC ξ hS) (norm_nonneg _)
        · have hv : vLp b ξ = _ := hξ
          rw [hv, Set.indicator_of_notMem hS, mul_zero, norm_zero, mul_zero])
  exact ⟨⟨⟨u0, hu0_sec⟩, hu_dom⟩, fun b => by rw [hu0_f]; exact (hdiff_mem b).coeFn_toLp⟩

private lemma diracSectorWeight_ball_inner_term {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    {y z : SectorLp (diracModeMeasure m) false n} (R : ℕ) (u : diracSectorWeightDomain hm n w)
    (b : Fin n → Bool × Fin 2)
    (hu_ae : (diracRapidityFourierN hm n u.1.1 b : E3N n → ℂ) =ᵐ[volume]
      (Metric.closedBall (0 : E3N n) R).indicator fun ξ =>
        (w ξ : ℂ) * diracRapidityFourierN hm n y.1 b ξ - diracRapidityFourierN hm n z.1 b ξ) :
    ⟪diracRapidityFourierN hm n u.1.1 b, diracRapidityFourierN hm n u.1.1 b⟫_ℂ =
      (∫ ξ : E3N n, star (diracRapidityFourierN hm n u.1.1 b ξ) * ((w ξ : ℂ) * diracRapidityFourierN hm n y.1 b ξ)) -
        ∫ ξ : E3N n, star (diracRapidityFourierN hm n u.1.1 b ξ) * diracRapidityFourierN hm n z.1 b ξ := by
  have hint1 : Integrable (fun ξ : E3N n =>
      star (diracRapidityFourierN hm n u.1.1 b ξ) * ((w ξ : ℂ) * diracRapidityFourierN hm n y.1 b ξ)) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (diracRapidityFourierN hm n (diracSectorWeightOp hm n w hw_perm u).1 b)
      (diracRapidityFourierN hm n y.1 b)).congr (by
        filter_upwards [diracRapidityFourierN_sectorWeightOp hm n w hw_perm u b] with ξ hξ
        change diracRapidityFourierN hm n y.1 b ξ *
            star (diracRapidityFourierN hm n (diracSectorWeightOp hm n w hw_perm u).1 b ξ) = _
        rw [hξ, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; ring)
  have hint2 : Integrable (fun ξ : E3N n =>
      star (diracRapidityFourierN hm n u.1.1 b ξ) * diracRapidityFourierN hm n z.1 b ξ) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (diracRapidityFourierN hm n u.1.1 b)
      (diracRapidityFourierN hm n z.1 b)).congr (ae_of_all _ fun ξ => by
        change diracRapidityFourierN hm n z.1 b ξ * star (diracRapidityFourierN hm n u.1.1 b ξ) = _; ring)
  rw [L2.inner_def, ← integral_sub hint1 hint2]
  refine integral_congr_ae (hu_ae.mono fun ξ hξ => ?_)
  change diracRapidityFourierN hm n u.1.1 b ξ * star (diracRapidityFourierN hm n u.1.1 b ξ) =
    star (diracRapidityFourierN hm n u.1.1 b ξ) * ((w ξ : ℂ) * diracRapidityFourierN hm n y.1 b ξ) -
      star (diracRapidityFourierN hm n u.1.1 b ξ) * diracRapidityFourierN hm n z.1 b ξ
  by_cases hS : ξ ∈ Metric.closedBall (0 : E3N n) R
  · rw [hξ, Set.indicator_of_mem hS]
    exact (by ring : ((w ξ : ℂ) * diracRapidityFourierN hm n y.1 b ξ - diracRapidityFourierN hm n z.1 b ξ) *
        star ((w ξ : ℂ) * diracRapidityFourierN hm n y.1 b ξ - diracRapidityFourierN hm n z.1 b ξ) =
      star ((w ξ : ℂ) * diracRapidityFourierN hm n y.1 b ξ - diracRapidityFourierN hm n z.1 b ξ) *
          ((w ξ : ℂ) * diracRapidityFourierN hm n y.1 b ξ) -
        star ((w ξ : ℂ) * diracRapidityFourierN hm n y.1 b ξ - diracRapidityFourierN hm n z.1 b ξ) *
          diracRapidityFourierN hm n z.1 b ξ)
  · rw [hξ, Set.indicator_of_notMem hS]; simp

private lemma diracSectorWeightOp_selfAdjoint_ball {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_cont : Continuous w)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    {y z : SectorLp (diracModeMeasure m) false n}
    (h : ∀ u : diracSectorWeightDomain hm n w, ⟪diracSectorWeightOp hm n w hw_perm u, y⟫_ℂ = ⟪u.1, z⟫_ℂ)
    (bs : Fin n → Bool × Fin 2) (R : ℕ) :
    ∀ᵐ ξ ∂(volume : Measure (E3N n)),
      (Metric.closedBall (0 : E3N n) R).indicator
        (fun ξ => (w ξ : ℂ) * diracRapidityFourierN hm n y.1 bs ξ - diracRapidityFourierN hm n z.1 bs ξ) ξ = 0 := by
  obtain ⟨u, hu_ae⟩ := diracSectorWeight_ball_exists hm n w hw_cont hw_perm y z R
  have h0 : ⟪diracSectorWeightOp hm n w hw_perm u, y⟫_ℂ - ⟪u.1, z⟫_ℂ = 0 := sub_eq_zero.mpr (h u)
  have hu0 : diracRapidityFourierN hm n u.1.1 = 0 := by
    have hinner : ⟪diracRapidityFourierN hm n u.1.1, diracRapidityFourierN hm n u.1.1⟫_ℂ = 0 := by
      have h1 : ⟪diracSectorWeightOp hm n w hw_perm u, y⟫_ℂ =
          ∑ b : Fin n → Bool × Fin 2, ∫ ξ : E3N n,
            star (diracRapidityFourierN hm n u.1.1 b ξ) * ((w ξ : ℂ) * diracRapidityFourierN hm n y.1 b ξ) := by
        rw [diracSectorWeightOp_inner]
        exact Finset.sum_congr rfl fun b _ => integral_congr_ae (ae_of_all _ fun ξ => by ring)
      have h2 : ⟪u.1, z⟫_ℂ =
          ∑ b : Fin n → Bool × Fin 2, ∫ ξ : E3N n,
            star (diracRapidityFourierN hm n u.1.1 b ξ) * diracRapidityFourierN hm n z.1 b ξ := by
        change ⟪u.1.1, z.1⟫_ℂ = _
        rw [← (diracRapidityFourierN hm n).inner_map_map, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun b _ => by
          rw [L2.inner_def]; exact integral_congr_ae (ae_of_all _ fun ξ => by
            change diracRapidityFourierN hm n z.1 b ξ * star (diracRapidityFourierN hm n u.1.1 b ξ) = _; ring)
      rw [h1, h2, ← Finset.sum_sub_distrib] at h0
      rw [PiLp.inner_apply, ← h0]
      exact Finset.sum_congr rfl fun b _ => diracSectorWeight_ball_inner_term hm n w hw_perm R u b (hu_ae b)
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp hinner
  filter_upwards [hu_ae bs, Lp.coeFn_zero ℂ 2 (volume : Measure (E3N n))] with ξ h1 h2
  rw [← h1, hu0, PiLp.zero_apply, h2]; rfl

lemma diracSectorWeightOp_selfAdjoint {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_cont : Continuous w)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    {y z : SectorLp (diracModeMeasure m) false n}
    (h : ∀ u : diracSectorWeightDomain hm n w, ⟪diracSectorWeightOp hm n w hw_perm u, y⟫_ℂ = ⟪u.1, z⟫_ℂ) :
    ∃ hy : y ∈ diracSectorWeightDomain hm n w, diracSectorWeightOp hm n w hw_perm ⟨y, hy⟩ = z := by
  have hae (bs : Fin n → Bool × Fin 2) :
      (fun ξ : E3N n => (w ξ : ℂ) * diracRapidityFourierN hm n y.1 bs ξ) =ᵐ[volume]
        diracRapidityFourierN hm n z.1 bs := by
    filter_upwards [ae_all_iff.mpr (diracSectorWeightOp_selfAdjoint_ball hm n w hw_cont hw_perm h bs)] with ξ hξ
    have hmem : ξ ∈ Metric.closedBall (0 : E3N n) (Nat.ceil ‖ξ‖) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact Nat.le_ceil ‖ξ‖
    have h0 := hξ (Nat.ceil ‖ξ‖); rw [Set.indicator_of_mem hmem] at h0; exact sub_eq_zero.mp h0
  have hy : y ∈ diracSectorWeightDomain hm n w := fun bs => (Lp.memLp (diracRapidityFourierN hm n z.1 bs)).ae_eq (hae bs).symm
  refine ⟨hy, Subtype.ext ((diracRapidityFourierN hm n).injective (by
    ext bs : 1; apply Lp.ext; exact (diracRapidityFourierN_sectorWeightOp hm n w hw_perm ⟨y, hy⟩ bs).trans (hae bs)))⟩

/-! ### Section 2: Full-Fock Spectral Multiplication `diracFockWeightOp` -/

private lemma diracFockWeightDomain_add_mem {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ)
    {Φ Ψ : FermionicFockHilbert m}
    (hΦs : ∀ n, Φ n ∈ diracSectorWeightDomain hm n (w n))
    (hΦsum : Summable fun n : ℕ => ‖diracSectorWeightOp hm n (w n) (hw_perm n) ⟨Φ n, hΦs n⟩‖ ^ 2)
    (hΨs : ∀ n, Ψ n ∈ diracSectorWeightDomain hm n (w n))
    (hΨsum : Summable fun n : ℕ => ‖diracSectorWeightOp hm n (w n) (hw_perm n) ⟨Ψ n, hΨs n⟩‖ ^ 2) :
    ∃ hsec : ∀ n, (Φ + Ψ) n ∈ diracSectorWeightDomain hm n (w n),
      Summable fun n : ℕ => ‖diracSectorWeightOp hm n (w n) (hw_perm n) ⟨(Φ + Ψ) n, hsec n⟩‖ ^ 2 := by
  have hsec : ∀ n, (Φ + Ψ) n ∈ diracSectorWeightDomain hm n (w n) := fun n =>
    (congr_fun (lp.coeFn_add Φ Ψ) n).symm ▸ (diracSectorWeightDomain hm n (w n)).add_mem (hΦs n) (hΨs n)
  refine ⟨hsec, ((hΦsum.add hΨsum).mul_left 2).of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_⟩
  have hsub : (⟨(Φ + Ψ) n, hsec n⟩ : diracSectorWeightDomain hm n (w n)) = ⟨Φ n, hΦs n⟩ + ⟨Ψ n, hΨs n⟩ :=
    Subtype.ext (congr_fun (lp.coeFn_add Φ Ψ) n)
  rw [hsub, map_add]
  set a := diracSectorWeightOp hm n (w n) (hw_perm n) ⟨Φ n, hΦs n⟩
  set b := diracSectorWeightOp hm n (w n) (hw_perm n) ⟨Ψ n, hΨs n⟩
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have ha : 0 ≤ ‖a‖ := norm_nonneg a
  have hb : 0 ≤ ‖b‖ := norm_nonneg b
  have hab : 0 ≤ ‖a + b‖ := norm_nonneg (a + b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma diracFockWeightDomain_smul_mem {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ)
    (c : ℂ) {Φ : FermionicFockHilbert m}
    (hΦs : ∀ n, Φ n ∈ diracSectorWeightDomain hm n (w n))
    (hΦsum : Summable fun n : ℕ => ‖diracSectorWeightOp hm n (w n) (hw_perm n) ⟨Φ n, hΦs n⟩‖ ^ 2) :
    ∃ hsec : ∀ n, (c • Φ) n ∈ diracSectorWeightDomain hm n (w n),
      Summable fun n : ℕ => ‖diracSectorWeightOp hm n (w n) (hw_perm n) ⟨(c • Φ) n, hsec n⟩‖ ^ 2 := by
  have hsec : ∀ n, (c • Φ) n ∈ diracSectorWeightDomain hm n (w n) := fun n =>
    (congr_fun (lp.coeFn_smul c Φ) n).symm ▸ (diracSectorWeightDomain hm n (w n)).smul_mem c (hΦs n)
  refine ⟨hsec, (hΦsum.mul_left (‖c‖ ^ 2)).congr fun n => ?_⟩
  have hsub : (⟨(c • Φ) n, hsec n⟩ : diracSectorWeightDomain hm n (w n)) = c • ⟨Φ n, hΦs n⟩ :=
    Subtype.ext (congr_fun (lp.coeFn_smul c Φ) n)
  rw [hsub, map_smul, norm_smul, mul_pow]

/-- General full-Fock weight domain `⨁_n diracSectorWeightDomain hm n (w n)`. -/
def diracFockWeightDomain {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ) :
    Submodule ℂ (FermionicFockHilbert m) where
  carrier := { Ψ | ∃ hsec : ∀ n, Ψ n ∈ diracSectorWeightDomain hm n (w n),
    Summable fun n : ℕ => ‖diracSectorWeightOp hm n (w n) (hw_perm n) ⟨Ψ n, hsec n⟩‖ ^ 2 }
  zero_mem' := ⟨fun n => (diracSectorWeightDomain hm n (w n)).zero_mem, by
    have h0 (n : ℕ) : (⟨(0 : FermionicFockHilbert m) n, (diracSectorWeightDomain hm n (w n)).zero_mem⟩ :
        diracSectorWeightDomain hm n (w n)) = 0 := Subtype.ext rfl
    exact summable_zero.congr fun n => by rw [h0 n, map_zero, norm_zero, zero_pow two_ne_zero]⟩
  add_mem' := fun ⟨hΦs, hΦsum⟩ ⟨hΨs, hΨsum⟩ =>
    diracFockWeightDomain_add_mem hm w hw_perm hΦs hΦsum hΨs hΨsum
  smul_mem' c := fun ⟨hΦs, hΦsum⟩ =>
    diracFockWeightDomain_smul_mem hm w hw_perm c hΦs hΦsum

private def diracFockWeightOpFun {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ)
    (Φ : diracFockWeightDomain hm w hw_perm) : FermionicFockHilbert m :=
  ⟨fun n => diracSectorWeightOp hm n (w n) (hw_perm n) ⟨Φ.1 n, Φ.2.1 n⟩,
    memℓp_gen (by simpa using Φ.2.2)⟩

private lemma diracFockWeightOpFun_add {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ)
    (Φ Ψ : diracFockWeightDomain hm w hw_perm) :
    diracFockWeightOpFun hm w hw_perm (Φ + Ψ) =
      diracFockWeightOpFun hm w hw_perm Φ + diracFockWeightOpFun hm w hw_perm Ψ :=
  lp.ext (funext fun n => by
    have hsub : (⟨(Φ + Ψ).1 n, (Φ + Ψ).2.1 n⟩ : diracSectorWeightDomain hm n (w n)) =
        ⟨Φ.1 n, Φ.2.1 n⟩ + ⟨Ψ.1 n, Ψ.2.1 n⟩ :=
      Subtype.ext (congr_fun (lp.coeFn_add Φ.1 Ψ.1) n)
    have hR : (diracFockWeightOpFun hm w hw_perm Φ + diracFockWeightOpFun hm w hw_perm Ψ) n =
        diracFockWeightOpFun hm w hw_perm Φ n + diracFockWeightOpFun hm w hw_perm Ψ n :=
      congr_fun (lp.coeFn_add _ _) n
    rw [hR]
    exact (congr_arg (diracSectorWeightOp hm n (w n) (hw_perm n)) hsub).trans
      (map_add (diracSectorWeightOp hm n (w n) (hw_perm n)) _ _))

private lemma diracFockWeightOpFun_smul {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ)
    (c : ℂ) (Φ : diracFockWeightDomain hm w hw_perm) :
    diracFockWeightOpFun hm w hw_perm (c • Φ) =
      c • diracFockWeightOpFun hm w hw_perm Φ :=
  lp.ext (funext fun n => by
    have hsub : (⟨(c • Φ).1 n, (c • Φ).2.1 n⟩ : diracSectorWeightDomain hm n (w n)) =
        c • ⟨Φ.1 n, Φ.2.1 n⟩ :=
      Subtype.ext (congr_fun (lp.coeFn_smul c Φ.1) n)
    have hR : (c • diracFockWeightOpFun hm w hw_perm Φ) n =
        c • diracFockWeightOpFun hm w hw_perm Φ n :=
      congr_fun (lp.coeFn_smul c _) n
    rw [hR]
    exact (congr_arg (diracSectorWeightOp hm n (w n) (hw_perm n)) hsub).trans
      (map_smul (diracSectorWeightOp hm n (w n) (hw_perm n)) c _))

/-- General full-Fock weight operator `⨁_n diracSectorWeightOp hm n (w n)`. -/
def diracFockWeightOp {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ) :
    diracFockWeightDomain hm w hw_perm →ₗ[ℂ] FermionicFockHilbert m where
  toFun := diracFockWeightOpFun hm w hw_perm
  map_add' := diracFockWeightOpFun_add hm w hw_perm
  map_smul' := diracFockWeightOpFun_smul hm w hw_perm

theorem diracFockWeightOp_symm {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ)
    (Φ Ψ : diracFockWeightDomain hm w hw_perm) :
    ⟪diracFockWeightOp hm w hw_perm Φ, Ψ.1⟫_ℂ = ⟪Φ.1, diracFockWeightOp hm w hw_perm Ψ⟫_ℂ :=
  (lp.inner_eq_tsum (𝕜 := ℂ) (diracFockWeightOp hm w hw_perm Φ) Ψ.1).trans <|
    (tsum_congr fun n => diracSectorWeightOp_symm hm n (w n) (hw_perm n) ⟨Φ.1 n, Φ.2.1 n⟩ ⟨Ψ.1 n, Ψ.2.1 n⟩).trans
      (lp.inner_eq_tsum (𝕜 := ℂ) Φ.1 (diracFockWeightOp hm w hw_perm Ψ)).symm

theorem diracFockWeightOp_nonneg {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_pos : ∀ n ξ, 0 < w n ξ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ)
    (Φ : diracFockWeightDomain hm w hw_perm) :
    0 ≤ (⟪Φ.1, diracFockWeightOp hm w hw_perm Φ⟫_ℂ).re := by
  rw [lp.inner_eq_tsum (𝕜 := ℂ) Φ.1 (diracFockWeightOp hm w hw_perm Φ)]
  have hs : Summable fun n : ℕ => ⟪Φ.1 n, diracFockWeightOp hm w hw_perm Φ n⟫_ℂ :=
    ((fermionicFockHilbert_summable_norm_sq m Φ.1).add
      (fermionicFockHilbert_summable_norm_sq m (diracFockWeightOp hm w hw_perm Φ))).of_norm_bounded fun n => by
        have := norm_inner_le_norm (𝕜 := ℂ) (Φ.1 n) (diracFockWeightOp hm w hw_perm Φ n)
        nlinarith [sq_nonneg (‖Φ.1 n‖ - ‖diracFockWeightOp hm w hw_perm Φ n‖)]
  change 0 ≤ Complex.reCLM (∑' n, ⟪Φ.1 n, diracFockWeightOp hm w hw_perm Φ n⟫_ℂ)
  rw [Complex.reCLM.map_tsum hs]
  exact tsum_nonneg fun n => diracSectorWeightOp_nonneg hm n (w n) (hw_pos n) (hw_perm n) ⟨Φ.1 n, Φ.2.1 n⟩

theorem diracFockWeightOp_injective {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_pos : ∀ n ξ, 0 < w n ξ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ) :
    Function.Injective (diracFockWeightOp hm w hw_perm) := fun _ _ h =>
  Subtype.ext (lp.ext (funext fun n => congr_arg Subtype.val
    (diracSectorWeightOp_injective hm n (w n) (hw_pos n) (hw_perm n)
      (congr_arg (fun χ : FermionicFockHilbert m => χ n) h))))

private lemma diracFockWeightOp_selfAdjoint_sector {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ)
    {y z : FermionicFockHilbert m}
    (h : ∀ u : diracFockWeightDomain hm w hw_perm, ⟪diracFockWeightOp hm w hw_perm u, y⟫_ℂ = ⟪u.1, z⟫_ℂ)
    (n : ℕ) (u : diracSectorWeightDomain hm n (w n)) :
    ⟪diracSectorWeightOp hm n (w n) (hw_perm n) u, y n⟫_ℂ = ⟪u.1, z n⟫_ℂ := by
  let Udom : FermionicFockDom m := DFinsupp.single n u.1
  let U : FermionicFockHilbert m := fermionicDomEmbed m Udom
  have hU_sec (k : ℕ) : U k ∈ diracSectorWeightDomain hm k (w k) := by
    change Udom k ∈ _; by_cases hk : k = n
    · subst hk; simp [Udom, u.2]
    · rw [show Udom k = 0 from DFinsupp.single_eq_of_ne hk]; exact (diracSectorWeightDomain hm k (w k)).zero_mem
  have hU_sum : Summable fun k : ℕ => ‖diracSectorWeightOp hm k (w k) (hw_perm k) ⟨U k, hU_sec k⟩‖ ^ 2 :=
    summable_of_ne_finset_zero (s := {n}) fun k hk => by
      have hne : k ≠ n := Finset.notMem_singleton.mp hk
      have hz : (⟨U k, hU_sec k⟩ : diracSectorWeightDomain hm k (w k)) = 0 :=
        Subtype.ext (by change Udom k = 0; exact DFinsupp.single_eq_of_ne hne)
      rw [hz, map_zero, norm_zero, zero_pow two_ne_zero]
  have hU : (∑' k : ℕ, ⟪diracFockWeightOp hm w hw_perm ⟨U, hU_sec, hU_sum⟩ k, y k⟫_ℂ) =
      ∑' k : ℕ, ⟪U k, z k⟫_ℂ :=
    (lp.inner_eq_tsum (𝕜 := ℂ) (diracFockWeightOp hm w hw_perm ⟨U, hU_sec, hU_sum⟩) y).symm.trans
      ((h ⟨U, hU_sec, hU_sum⟩).trans (lp.inner_eq_tsum (𝕜 := ℂ) U z))
  have hL : (∑' k : ℕ, ⟪diracFockWeightOp hm w hw_perm ⟨U, hU_sec, hU_sum⟩ k, y k⟫_ℂ) =
      ⟪diracSectorWeightOp hm n (w n) (hw_perm n) u, y n⟫_ℂ := by
    refine (tsum_eq_single n fun k hk => ?_).trans ?_
    · have hz : (⟨U k, hU_sec k⟩ : diracSectorWeightDomain hm k (w k)) = 0 :=
        Subtype.ext (by change Udom k = 0; exact DFinsupp.single_eq_of_ne hk)
      change ⟪diracSectorWeightOp hm k (w k) (hw_perm k) ⟨U k, hU_sec k⟩, y k⟫_ℂ = 0
      rw [hz, map_zero, inner_zero_left (𝕜 := ℂ)]
    · exact congr_arg (fun v => ⟪diracSectorWeightOp hm n (w n) (hw_perm n) v, y n⟫_ℂ)
        (Subtype.ext (by change Udom n = u.1; exact DFinsupp.single_eq_same))
  have hR : (∑' k : ℕ, ⟪U k, z k⟫_ℂ) = ⟪u.1, z n⟫_ℂ := by
    refine (tsum_eq_single n fun k hk => ?_).trans ?_
    · change ⟪Udom k, z k⟫_ℂ = 0
      rw [show Udom k = 0 from DFinsupp.single_eq_of_ne hk, inner_zero_left (𝕜 := ℂ)]
    · change ⟪Udom n, z n⟫_ℂ = ⟪u.1, z n⟫_ℂ
      rw [show Udom n = u.1 from DFinsupp.single_eq_same]
  exact hL.symm.trans (hU.trans hR)

theorem diracFockWeightOp_selfAdjoint {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_cont : ∀ n, Continuous (w n))
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ)
    {y z : FermionicFockHilbert m}
    (h : ∀ u : diracFockWeightDomain hm w hw_perm, ⟪diracFockWeightOp hm w hw_perm u, y⟫_ℂ = ⟪u.1, z⟫_ℂ) :
    ∃ hy : y ∈ diracFockWeightDomain hm w hw_perm, diracFockWeightOp hm w hw_perm ⟨y, hy⟩ = z := by
  have hsec (n : ℕ) : ∃ hyn : y n ∈ diracSectorWeightDomain hm n (w n),
      diracSectorWeightOp hm n (w n) (hw_perm n) ⟨y n, hyn⟩ = z n :=
    diracSectorWeightOp_selfAdjoint hm n (w n) (hw_cont n) (hw_perm n)
      (diracFockWeightOp_selfAdjoint_sector hm w hw_perm h n)
  have hy : y ∈ diracFockWeightDomain hm w hw_perm :=
    ⟨fun n => (hsec n).1, (fermionicFockHilbert_summable_norm_sq m z).congr fun n => by rw [(hsec n).2]⟩
  exact ⟨hy, lp.ext (funext fun n => (hsec n).2)⟩

theorem diracFockWeightOp_closed {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_cont : ∀ n, Continuous (w n))
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ) :
    IsClosed { p : FermionicFockHilbert m × FermionicFockHilbert m |
      ∃ h : p.1 ∈ diracFockWeightDomain hm w hw_perm, diracFockWeightOp hm w hw_perm ⟨p.1, h⟩ = p.2 } := by
  have heq : { p : FermionicFockHilbert m × FermionicFockHilbert m |
      ∃ h : p.1 ∈ diracFockWeightDomain hm w hw_perm, diracFockWeightOp hm w hw_perm ⟨p.1, h⟩ = p.2 } =
      ⋂ u : diracFockWeightDomain hm w hw_perm,
        { p : FermionicFockHilbert m × FermionicFockHilbert m |
          ⟪diracFockWeightOp hm w hw_perm u, p.1⟫_ℂ = ⟪u.1, p.2⟫_ℂ } := by
    ext ⟨y, z⟩; simp only [Set.mem_ofPred_eq, Set.mem_iInter]; constructor
    · rintro ⟨hy, hEq⟩ u; rw [← hEq]; exact diracFockWeightOp_symm hm w hw_perm u ⟨y, hy⟩
    · exact diracFockWeightOp_selfAdjoint hm w hw_cont hw_perm
  rw [heq]; exact isClosed_iInter fun u => isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)

theorem diracWedgeConjFock_fockWeightOp_closed {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_cont : ∀ n, Continuous (w n))
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ) :
    IsClosed { p : FermionicFockHilbert m × FermionicFockHilbert m |
      ∃ h : p.1 ∈ diracFockWeightDomain hm w hw_perm,
        diracWedgeConjFock hm (diracFockWeightOp hm w hw_perm ⟨p.1, h⟩) = p.2 } := by
  have hpre : { p : FermionicFockHilbert m × FermionicFockHilbert m |
      ∃ h : p.1 ∈ diracFockWeightDomain hm w hw_perm,
        diracWedgeConjFock hm (diracFockWeightOp hm w hw_perm ⟨p.1, h⟩) = p.2 } =
      (fun p : FermionicFockHilbert m × FermionicFockHilbert m => (p.1, diracWedgeConjFock hm p.2)) ⁻¹'
        { q | ∃ h : q.1 ∈ diracFockWeightDomain hm w hw_perm, diracFockWeightOp hm w hw_perm ⟨q.1, h⟩ = q.2 } := by
    ext ⟨x, y⟩; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; constructor
    · rintro ⟨hx, hEq⟩; rw [← hEq]; exact ⟨hx, (diracWedgeConjFock_involutive hm _).symm⟩
    · rintro ⟨hx, hxy⟩; exact ⟨hx, by rw [hxy, diracWedgeConjFock_involutive]⟩
  rw [hpre]
  exact (diracFockWeightOp_closed hm w hw_cont hw_perm).preimage
    (continuous_fst.prodMk ((diracWedgeConjFock hm).continuous.comp continuous_snd))

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
