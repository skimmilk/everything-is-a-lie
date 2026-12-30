/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletHalfMeasure

/-!
# `D₄` Square Symmetries and Canonical Set-Indexed Continuum Half-Dirichlet Schwinger Functions

Proves that `dirHDSchwinger` depends only on the geometric open square `Ω = dirSquare θ a L`:

1. **Measure-Preserving Mode Involutions (`dirTimeReflect`, `dirSwap`):**
   exact invariance of `gffMeasure (2 * m)`, `dirWick`, and `dirHDActionUnit`, giving exact 90°
   self-rotation invariance `dirHDSchwinger_add_half_pi`.
2. **Exact Classification of Equal Open Squares (`dirSquare_eq_classify`):**
   `dirSquare θ₁ a₁ L₁ = dirSquare θ₂ a₂ L₂` (`L₁, L₂ > 0`) implies `a₁ = a₂`, `L₁ = L₂`, and
   `Real.sin (θ₁ - θ₂) * Real.cos (θ₁ - θ₂) = 0`.
3. **Canonical Set-Indexed Schwinger Functions (`dirHDSchwingerSet`):**
   proves `dirHDSchwingerSet_dirSquare`, `dirHDSchwingerSet_euclidAct` (exact `ISO(2) = ℝ² ⋊ SO(2)`
   covariance for all `IsDirSquare Ω`), and `dirHDSchwingerSet_update_sub`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Classical
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Measure-Preserving Mode Involutions and `D₄` Square Symmetry -/

/-- Measure-preserving mode involution on `GFFSample` corresponding to `x ↦ (1 - x₁, x₂)`. -/
def dirTimeReflect (ω : GFFSample) : GFFSample :=
  fun k => (if Even k.1.toNat then (-1 : ℝ) else 1) * ω k

/-- Measure-preserving mode involution on `GFFSample` corresponding to `(x₁, x₂) ↦ (x₂, x₁)`. -/
def dirSwap (ω : GFFSample) : GFFSample := fun k => ω (k.2, k.1)

theorem dirTimeReflect_involutive : Function.Involutive dirTimeReflect := fun ω => funext fun k => by
  unfold dirTimeReflect; split_ifs <;> ring

theorem dirSwap_involutive : Function.Involutive dirSwap := fun _ => funext fun ⟨_, _⟩ => rfl

theorem measurable_dirTimeReflect : Measurable dirTimeReflect :=
  measurable_pi_lambda _ fun k => measurable_const.mul (measurable_pi_apply k)

theorem measurable_dirSwap : Measurable dirSwap :=
  measurable_pi_lambda _ fun k => measurable_pi_apply (k.2, k.1)

theorem measurePreserving_dirTimeReflect (m : ℝ) (hm : 0 < m) :
    MeasurePreserving dirTimeReflect (gffMeasure (2 * m) (by positivity)) (gffMeasure (2 * m) (by positivity)) := by
  have h2m : 0 < 2 * m := by positivity
  refine ⟨measurable_dirTimeReflect, ?_⟩
  unfold gffMeasure dirTimeReflect
  rw [Measure.infinitePi_map_pi (f := fun k x => (if Even k.1.toNat then (-1 : ℝ) else 1) * x)
    (μ := fun k => gaussianReal 0 (gffModeVar (2 * m) h2m k)) (fun _ => measurable_const.mul measurable_id)]
  refine congrArg Measure.infinitePi (funext fun k => ?_)
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1; apply Subtype.ext; split_ifs <;> simp

theorem measurePreserving_dirSwap (m : ℝ) (hm : 0 < m) :
    MeasurePreserving dirSwap (gffMeasure (2 * m) (by positivity)) (gffMeasure (2 * m) (by positivity)) := by
  have h2m : 0 < 2 * m := by positivity
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.prodComm ℤ ℤ
  have hvar : ∀ k : ℤ × ℤ, gffModeVar (2 * m) h2m (e k) = gffModeVar (2 * m) h2m k := fun k =>
    Subtype.ext (by change (gffEig (2 * m) (k.2, k.1))⁻¹ = (gffEig (2 * m) k)⁻¹; unfold gffEig; ring_nf)
  have hcomp : dirSwap = MeasurableEquiv.piCongrLeft (fun _ : ℤ × ℤ => ℝ) e := funext fun ω => funext fun k => by
    change ω (k.2, k.1) = Equiv.piCongrLeft (fun _ : ℤ × ℤ => ℝ) e ω k
    rw [Equiv.piCongrLeft_apply_eq_cast]; rfl
  refine ⟨measurable_dirSwap, ?_⟩
  rw [hcomp]; unfold gffMeasure
  conv_lhs => rw [show (fun k => gaussianReal 0 (gffModeVar (2 * m) h2m k)) =
    fun k => gaussianReal 0 (gffModeVar (2 * m) h2m (e k)) from funext fun k => by rw [hvar k]]
  exact Measure.infinitePi_map_piCongrLeft (fun k => gaussianReal 0 (gffModeVar (2 * m) h2m k)) e

lemma sin1D_one_sub (n : ℕ) (t : ℝ) :
    sin1D n (1 - t) = (if Even n then (-1 : ℝ) else 1) * sin1D n t := by
  unfold sin1D; by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn, if_neg hn]
    have harg : Real.pi * (n : ℝ) * (1 - t) = -(Real.pi * (n : ℝ) * t) + (n : ℝ) * Real.pi := by ring
    rw [harg, Real.sin_add_nat_mul_pi, Real.sin_neg]
    by_cases hev : Even n
    · rw [if_pos hev, hev.neg_one_pow]; ring
    · rw [if_neg hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]; ring

theorem dirWick_comp_timeReflect (m : ℝ) (K d : ℕ) {g : ℝ × ℝ → ℝ}
    (hg_int : IntegrableOn g unitSquare volume) (ω : GFFSample) :
    dirWick m K d g (dirTimeReflect ω) = dirWick m K d (fun y => g (timeReflect y)) ω := by
  have hphi : ∀ y : ℝ × ℝ, phiDir K (dirTimeReflect ω) y = phiDir K ω (timeReflect y) := fun y => by
    unfold phiDir linMode dirTimeReflect; refine Finset.sum_congr rfl fun k _ => ?_
    unfold sin2D timeReflect; dsimp only; rw [sin1D_one_sub]; ring
  have hvar : ∀ y : ℝ × ℝ, dirVar m K y = dirVar m K (timeReflect y) := fun y => by
    unfold dirVar dirCov; refine Finset.sum_congr rfl fun k _ => ?_
    unfold sin2D timeReflect; dsimp only; rw [sin1D_one_sub]; split_ifs <;> ring
  have hmp1D : MeasurePreserving (fun s : ℝ => 1 - s) (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have h1 := (Measure.measurePreserving_sub_left volume (1 : ℝ)).restrict_preimage (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
    rwa [show (fun s : ℝ => 1 - s) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 by
      ext s; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith] at h1
  have hmp : MeasurePreserving timeReflect (volume.restrict unitSquare) (volume.restrict unitSquare) := by
    rw [unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hmp1D.prod (MeasurePreserving.id _)
  unfold dirWick
  have heq : (fun x => wickPoly d (dirVar m K x) (phiDir K (dirTimeReflect ω) x) * g x) =
      (fun y => wickPoly d (dirVar m K y) (phiDir K ω y) * g (timeReflect y)) ∘ timeReflect :=
    funext fun x => by dsimp only [Function.comp_apply]; rw [hphi x, hvar x, timeReflect_involutive x]
  rw [heq]
  have hmeas : AEStronglyMeasurable (fun y => wickPoly d (dirVar m K y) (phiDir K ω y) * g (timeReflect y)) (volume.restrict unitSquare) := by
    have hphi_c : Continuous (phiDir K ω) :=
      continuous_finsetSum _ fun _ _ => (continuous_const.mul (continuous_sin2D _)).mul continuous_const
    have hW_c : ∀ n : ℕ, Continuous (fun q : ℝ × ℝ => wickPoly n q.1 q.2) := fun n => by
      induction n using Nat.strong_induction_on with
      | h n ih => match n with
        | 0 => exact continuous_const | 1 => exact continuous_snd
        | r + 2 => exact (continuous_snd.mul (ih (r + 1) (by omega))).sub ((continuous_const.mul continuous_fst).mul (ih r (by omega)))
    exact ((hW_c d).comp ((continuous_dirVar m K).prodMk hphi_c)).aestronglyMeasurable.mul
      (hg_int.1.comp_measurePreserving hmp)
  have h := integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hmeas)
  rw [hmp.map_eq] at h; exact h.symm

theorem dirWick_comp_swap (m : ℝ) (K d : ℕ) {g : ℝ × ℝ → ℝ}
    (hg_int : IntegrableOn g unitSquare volume) (ω : GFFSample) :
    dirWick m K d g (dirSwap ω) = dirWick m K d (fun y => g (y.2, y.1)) ω := by
  have hphi : ∀ y : ℝ × ℝ, phiDir K (dirSwap ω) y = phiDir K ω (y.2, y.1) := fun y => by
    unfold phiDir linMode dirSwap
    refine Finset.sum_nbij (fun k => (k.2, k.1))
      (fun k hk => by simp only [posBox2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢; exact ⟨hk.2, hk.1⟩)
      (fun a _ b _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun k hk => ⟨(k.2, k.1), Finset.mem_coe.mpr (by
        simp only [Finset.mem_coe, posBox2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢; exact ⟨hk.2, hk.1⟩), rfl⟩)
      fun k _ => by unfold sin2D; dsimp only; ring
  have hvar : ∀ y : ℝ × ℝ, dirVar m K y = dirVar m K (y.2, y.1) := fun y => by
    unfold dirVar dirCov
    refine Finset.sum_nbij (fun k => (k.2, k.1))
      (fun k hk => by simp only [posBox2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢; exact ⟨hk.2, hk.1⟩)
      (fun a _ b _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun k hk => ⟨(k.2, k.1), Finset.mem_coe.mpr (by
        simp only [Finset.mem_coe, posBox2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢; exact ⟨hk.2, hk.1⟩), rfl⟩)
      fun k _ => by
        have he : gffEig (2 * m) (k.2, k.1) = gffEig (2 * m) k := by unfold gffEig; ring
        rw [he]; unfold sin2D; dsimp only; ring
  have hmp : MeasurePreserving Prod.swap (volume.restrict unitSquare) (volume.restrict unitSquare) := by
    rw [unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Measure.measurePreserving_swap
  unfold dirWick
  have heq : (fun x : ℝ × ℝ => wickPoly d (dirVar m K x) (phiDir K (dirSwap ω) x) * g x) =
      (fun y : ℝ × ℝ => wickPoly d (dirVar m K y) (phiDir K ω y) * g (y.2, y.1)) ∘ Prod.swap :=
    funext fun x => by dsimp only [Function.comp_apply, Prod.swap]; rw [hphi x, hvar x]
  rw [heq]
  have hmeas : AEStronglyMeasurable (fun y : ℝ × ℝ => wickPoly d (dirVar m K y) (phiDir K ω y) * g (y.2, y.1)) (volume.restrict unitSquare) := by
    have hphi_c : Continuous (phiDir K ω) :=
      continuous_finsetSum _ fun _ _ => (continuous_const.mul (continuous_sin2D _)).mul continuous_const
    have hW_c : ∀ n : ℕ, Continuous (fun q : ℝ × ℝ => wickPoly n q.1 q.2) := fun n => by
      induction n using Nat.strong_induction_on with
      | h n ih => match n with
        | 0 => exact continuous_const | 1 => exact continuous_snd
        | r + 2 => exact (continuous_snd.mul (ih (r + 1) (by omega))).sub ((continuous_const.mul continuous_fst).mul (ih r (by omega)))
    exact ((hW_c d).comp ((continuous_dirVar m K).prodMk hphi_c)).aestronglyMeasurable.mul
      (hg_int.1.comp_measurePreserving hmp)
  have h := integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hmeas)
  rw [hmp.map_eq] at h; exact h.symm

theorem dirWickLimitRep_comp_mp (m : ℝ) (hm : 0 < m) {d : ℕ} (hd : 1 ≤ d)
    (T : GFFSample → GFFSample) (hT : MeasurePreserving T (gffMeasure (2 * m) (by positivity)) (gffMeasure (2 * m) (by positivity)))
    {g₁ g₂ : ℝ × ℝ → ℝ} (hg₁_m : Measurable g₁) (hg₂_m : Measurable g₂)
    (hg₁_i : IntegrableOn g₁ unitSquare volume) (hg₂_i : IntegrableOn g₂ unitSquare volume)
    (hg₁_s : IntegrableOn (fun x => (g₁ x) ^ 2) unitSquare volume) (hg₂_s : IntegrableOn (fun x => (g₂ x) ^ 2) unitSquare volume)
    (hstep : ∀ K ω, dirWick m K d g₁ (T ω) = dirWick m K d g₂ ω) :
    (fun ω => dirWickLimitRep m hm hd hg₁_m hg₁_i hg₁_s (T ω)) =ᵐ[gffMeasure (2 * m) (by positivity)]
      dirWickLimitRep m hm hd hg₂_m hg₂_i hg₂_s := by
  let μ := gffMeasure (2 * m) (by positivity)
  have hlim1 := tendsto_dirWickLp m hm hd hg₁_m hg₁_i hg₁_s
  have hlim2 := tendsto_dirWickLp m hm hd hg₂_m hg₂_i hg₂_s
  obtain ⟨ns₁, hns₁_m, hns₁_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) hlim1).exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂_m, hns₂_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) (hlim2.comp hns₁_m.tendsto_atTop)).exists_seq_tendsto_ae
  let φ := ns₁ ∘ ns₂
  have hc1 : ∀ r, (dirWickLp m hm (φ r) d hg₁_i : GFFSample → ℝ) =ᵐ[μ] dirWick m (φ r) d g₁ := fun r =>
    MemLp.coeFn_toLp (memLp_dirWick m hm (φ r) d hg₁_i 2 (by simp))
  have hc2 : ∀ r, (dirWickLp m hm (φ r) d hg₂_i : GFFSample → ℝ) =ᵐ[μ] dirWick m (φ r) d g₂ := fun r =>
    MemLp.coeFn_toLp (memLp_dirWick m hm (φ r) d hg₂_i 2 (by simp))
  filter_upwards [hT.quasiMeasurePreserving.ae hns₁_ae, hns₂_ae,
    hT.quasiMeasurePreserving.ae (dirWickLimitRep_ae_eq m hm hd hg₁_m hg₁_i hg₁_s),
    dirWickLimitRep_ae_eq m hm hd hg₂_m hg₂_i hg₂_s,
    ae_all_iff.mpr (fun r => hT.quasiMeasurePreserving.ae (hc1 r)), ae_all_iff.mpr hc2] with ω h1 h2 hr1 hr2 h1a h2a
  have hl1 : Tendsto (fun r => dirWick m (φ r) d g₂ ω) atTop (𝓝 (dirWickLimitRep m hm hd hg₁_m hg₁_i hg₁_s (T ω))) := by
    rw [hr1]; exact (h1.comp hns₂_m.tendsto_atTop).congr fun r => by rw [← hstep (φ r) ω]; exact h1a r
  have hl2 : Tendsto (fun r => dirWick m (φ r) d g₂ ω) atTop (𝓝 (dirWickLimitRep m hm hd hg₂_m hg₂_i hg₂_s ω)) := by
    rw [hr2]; exact h2.congr fun r => h2a r
  exact tendsto_nhds_unique hl1 hl2

theorem dirHDActionUnit_comp_timeReflect (m : ℝ) (hm : 0 < m) :
    (fun ω => dirHDActionUnit m hm (dirTimeReflect ω)) =ᵐ[gffMeasure (2 * m) (by positivity)] dirHDActionUnit m hm := by
  have hδ := dirWickShiftUnit_integrableOn_sq hm
  have h1i : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) unitSquare volume := integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  have h1s : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ) ^ 2) unitSquare volume := integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  have h4 := dirWickLimitRep_comp_mp m hm (by omega : 1 ≤ 4) dirTimeReflect (measurePreserving_dirTimeReflect m hm)
    measurable_const measurable_const h1i h1i h1s h1s (fun K ω => dirWick_comp_timeReflect m K 4 h1i ω)
  have h2 := dirWickLimitRep_comp_mp m hm (by omega : 1 ≤ 2) dirTimeReflect (measurePreserving_dirTimeReflect m hm)
    hδ.1 hδ.1 hδ.2.1 hδ.2.1 hδ.2.2 hδ.2.2 (fun K ω => by
      rw [dirWick_comp_timeReflect m K 2 hδ.2.1 ω]; simp_rw [dirWickShiftUnit_timeReflect])
  filter_upwards [h4, h2] with ω ha hb
  unfold dirHDActionUnit; rw [ha, hb]

theorem dirHDActionUnit_comp_swap (m : ℝ) (hm : 0 < m) :
    (fun ω => dirHDActionUnit m hm (dirSwap ω)) =ᵐ[gffMeasure (2 * m) (by positivity)] dirHDActionUnit m hm := by
  have hδ := dirWickShiftUnit_integrableOn_sq hm
  have hδ_sw : ∀ y : ℝ × ℝ, dirWickShiftUnit m (y.2, y.1) = dirWickShiftUnit m y := fun y => by
    unfold dirWickShiftUnit; congr 1; funext t; ring
  have h1i : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) unitSquare volume := integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  have h1s : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ) ^ 2) unitSquare volume := integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  have h4 := dirWickLimitRep_comp_mp m hm (by omega : 1 ≤ 4) dirSwap (measurePreserving_dirSwap m hm)
    measurable_const measurable_const h1i h1i h1s h1s (fun K ω => dirWick_comp_swap m K 4 h1i ω)
  have h2 := dirWickLimitRep_comp_mp m hm (by omega : 1 ≤ 2) dirSwap (measurePreserving_dirSwap m hm)
    hδ.1 hδ.1 hδ.2.1 hδ.2.1 hδ.2.2 hδ.2.2 (fun K ω => by
      rw [dirWick_comp_swap m K 2 hδ.2.1 ω]; simp_rw [hδ_sw])
  filter_upwards [h4, h2] with ω ha hb
  unfold dirHDActionUnit; rw [ha, hb]

/-- Exact 90° self-rotation invariance of `dirHDSchwinger` on the same geometric square. -/
theorem dirHDSchwinger_add_half_pi (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (hL : 0 < L) (n : ℕ) (f : Fin n → TestFnR2) :
    dirHDSchwinger m hm lam hlam (θ + Real.pi / 2) a L hL n f =
      dirHDSchwinger m hm lam hlam θ a L hL n f := by
  have hLm : 0 < L * m := mul_pos hL hm
  let μ := gffMeasure (2 * (L * m)) (by positivity)
  let T : GFFSample → GFFSample := fun ω => dirTimeReflect (dirSwap ω)
  have hT : MeasurePreserving T μ μ := (measurePreserving_dirTimeReflect (L * m) hLm).comp (measurePreserving_dirSwap (L * m) hLm)
  have hV : (fun ω => dirHDActionUnit (L * m) hLm (T ω)) =ᵐ[μ] dirHDActionUnit (L * m) hLm := by
    have h1 := (measurePreserving_dirSwap (L * m) hLm).quasiMeasurePreserving.ae (dirHDActionUnit_comp_timeReflect (L * m) hLm)
    filter_upwards [h1, dirHDActionUnit_comp_swap (L * m) hLm] with ω ha hb
    exact ha.trans hb
  have hpull : ∀ (i : Fin n) (y : ℝ × ℝ), dirPullback (θ + Real.pi / 2) a L (f i) y =
      dirPullback θ a L (f i) (1 - y.2, y.1) := fun i y => by
    unfold dirPullback unitToDirSquare euclidIsom; congr 1
    rw [rot2D_add, show rot2D (Real.pi / 2) (L * (y.1 - 1 / 2), L * (y.2 - 1 / 2)) =
        (L * ((1 - y.2) - 1 / 2), L * (y.1 - 1 / 2)) by
      unfold rot2D; rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; ext <;> ring]
  have hphi : ∀ i : Fin n, (fun ω => phiDirSquare m hm θ a L hL (f i) (T ω)) =ᵐ[μ]
      phiDirSquare m hm (θ + Real.pi / 2) a L hL (f i) := fun i => by
    have hstep : ∀ K ω, dirWick (L * m) K 1 (dirPullback θ a L (f i)) (T ω) =
        dirWick (L * m) K 1 (dirPullback (θ + Real.pi / 2) a L (f i)) ω := fun K ω => by
      dsimp only [T]
      have htr_i : IntegrableOn (fun y => dirPullback θ a L (f i) (timeReflect y)) unitSquare volume :=
        ((continuous_dirPullback θ a L (f i)).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      rw [dirWick_comp_timeReflect (L * m) K 1 (integrableOn_dirPullback θ a L (f i)).1,
        dirWick_comp_swap (L * m) K 1 htr_i]
      unfold dirWick; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [timeReflect]; rw [hpull i y]
    exact (dirWickLimitRep_comp_mp (L * m) hLm (by omega : 1 ≤ 1) T hT
      (measurable_dirPullback θ a L (f i)) (measurable_dirPullback (θ + Real.pi / 2) a L (f i))
      (integrableOn_dirPullback θ a L (f i)).1 (integrableOn_dirPullback (θ + Real.pi / 2) a L (f i)).1
      (integrableOn_dirPullback θ a L (f i)).2 (integrableOn_dirPullback (θ + Real.pi / 2) a L (f i)).2 hstep).mono
      fun ω hω => by unfold phiDirSquare phiDirUnit; dsimp only at hω ⊢; rw [hω]
  unfold dirHDSchwinger
  rw [integral_dirHDMeasure_eq, integral_dirHDMeasure_eq]; congr 1
  have hcomp : ∫ ω, Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm (T ω)) *
        (∏ i : Fin n, phiDirSquare m hm θ a L hL (f i) (T ω)) ∂μ =
      ∫ ω, Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω) *
        (∏ i : Fin n, phiDirSquare m hm θ a L hL (f i) ω) ∂μ := by
    have hmeas : AEStronglyMeasurable (fun ω => Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω) *
        ∏ i : Fin n, phiDirSquare m hm θ a L hL (f i) ω) μ :=
      ((Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionUnit (L * m) hLm))).mul
        (Finset.measurable_prod Finset.univ fun i _ => measurable_phiDirSquare m hm θ a L hL (f i))).aestronglyMeasurable
    have h := integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact hmeas)
    rw [hT.map_eq] at h; exact h.symm
  rw [← hcomp]; refine integral_congr_ae ?_
  filter_upwards [hV, ae_all_iff.mpr hphi] with ω hVω hφω
  rw [hVω]; congr 1; exact Finset.prod_congr rfl fun i _ => (hφω i).symm

/-! ### 2. Classification of Equal Squares and Canonical Set-Indexed `dirHDSchwingerSet` -/

/-- Exact classification of equal rotated/translated open squares:
`dirSquare θ₁ a₁ L₁ = dirSquare θ₂ a₂ L₂` (`L₁, L₂ > 0`) implies `a₁ = a₂`, `L₁ = L₂`, and
`sin (θ₁ - θ₂) * cos (θ₁ - θ₂) = 0`. -/
theorem dirSquare_eq_classify {θ₁ θ₂ : ℝ} {a₁ a₂ : ℝ × ℝ} {L₁ L₂ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (heq : dirSquare θ₁ a₁ L₁ = dirSquare θ₂ a₂ L₂) :
    a₁ = a₂ ∧ L₁ = L₂ ∧ Real.sin (θ₁ - θ₂) * Real.cos (θ₁ - θ₂) = 0 := by
  have hsym : ∀ (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (x : ℝ × ℝ),
      x ∈ dirSquare θ a L → (2 * a.1 - x.1, 2 * a.2 - x.2) ∈ dirSquare θ a L := fun θ a L x ⟨z, hz, hzx⟩ => by
    refine ⟨(-z.1, -z.2), ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩⟩, ?_⟩
    rw [← hzx]; ext <;> simp only [euclidIsom, rot2D] <;> ring
  have ha : a₁ = a₂ := by
    by_contra hne
    have hshift : ∀ x ∈ dirSquare θ₁ a₁ L₁, (x.1 + 2 * (a₂.1 - a₁.1), x.2 + 2 * (a₂.2 - a₁.2)) ∈ dirSquare θ₁ a₁ L₁ := fun x hx => by
      have h1 := hsym θ₁ a₁ L₁ x hx; rw [heq] at h1
      have h2 := hsym θ₂ a₂ L₂ _ h1; rw [← heq] at h2
      convert h2 using 1; ext <;> ring
    have ha1_mem : a₁ ∈ dirSquare θ₁ a₁ L₁ := ⟨(0, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by simp [euclidIsom, rot2D]⟩
    have hiter : ∀ k : ℕ, (a₁.1 + 2 * (k : ℝ) * (a₂.1 - a₁.1), a₁.2 + 2 * (k : ℝ) * (a₂.2 - a₁.2)) ∈ dirSquare θ₁ a₁ L₁ := fun k => by
      induction k with
      | zero => simpa using ha1_mem
      | succ k ih => convert hshift _ ih using 1; ext <;> push_cast <;> ring
    obtain ⟨R, hR⟩ := (isBounded_dirSquare θ₁ a₁ L₁).subset_closedBall a₁
    have hpos : (0 : ℝ) < max |a₂.1 - a₁.1| |a₂.2 - a₁.2| := by
      have hnn : (0 : ℝ) ≤ max |a₂.1 - a₁.1| |a₂.2 - a₁.2| := le_trans (abs_nonneg _) (le_max_left _ _)
      refine lt_of_le_of_ne hnn (Ne.symm fun h0 => hne ?_)
      have h1 : |a₂.1 - a₁.1| = 0 := le_antisymm (le_trans (le_max_left _ _) h0.le) (abs_nonneg _)
      have h2 : |a₂.2 - a₁.2| = 0 := le_antisymm (le_trans (le_max_right _ _) h0.le) (abs_nonneg _)
      exact Prod.ext (by linarith [abs_eq_zero.mp h1]) (by linarith [abs_eq_zero.mp h2])
    obtain ⟨k, hk⟩ := exists_nat_gt (R / (2 * max |a₂.1 - a₁.1| |a₂.2 - a₁.2|))
    have hmem := Metric.mem_closedBall.mp (hR (hiter k))
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hmem
    simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))] at hmem
    have hlt : R < 2 * (k : ℝ) * max |a₂.1 - a₁.1| |a₂.2 - a₁.2| := by
      have := (div_lt_iff₀ (by positivity)).mp hk; linarith
    have hle : 2 * (k : ℝ) * max |a₂.1 - a₁.1| |a₂.2 - a₁.2| ≤ R := by
      rw [mul_max_of_nonneg _ _ (by positivity)]; exact hmem
    linarith
  subst ha
  have hvol : ∀ (θ : ℝ) (L : ℝ), 0 < L → volume (dirSquare θ a₁ L) = ENNReal.ofReal (L ^ 2) := fun θ L hL => by
    unfold dirSquare
    have himg : euclidIsom θ a₁ '' centeredOpenSquare L = (euclidIsomMeasurableEquiv θ a₁).symm ⁻¹' centeredOpenSquare L := by
      ext x; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rwa [← euclidIsomMeasurableEquiv_apply, (euclidIsomMeasurableEquiv θ a₁).symm_apply_apply]
      · intro hx
        exact ⟨(euclidIsomMeasurableEquiv θ a₁).symm x, hx, by
          rw [← euclidIsomMeasurableEquiv_apply, (euclidIsomMeasurableEquiv θ a₁).apply_symm_apply]⟩
    have hmp_inv : MeasurePreserving (euclidIsomMeasurableEquiv θ a₁).symm volume volume :=
      (measurePreserving_euclidIsom θ a₁).symm (euclidIsomMeasurableEquiv θ a₁)
    rw [himg, centeredOpenSquare, hmp_inv.measure_preimage (isOpen_Ioo.prod isOpen_Ioo).measurableSet.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      show L / 2 - -L / 2 = L by ring, ← ENNReal.ofReal_mul hL.le, sq]
  have hL : L₁ = L₂ := by
    have hv := congrArg volume heq
    rw [hvol θ₁ L₁ hL₁, hvol θ₂ L₂ hL₂] at hv
    have hsq : L₁ ^ 2 = L₂ ^ 2 := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg L₁) (sq_nonneg L₂)).mp hv
    nlinarith
  subst hL
  refine ⟨rfl, rfl, ?_⟩
  let φ : ℝ := θ₁ - θ₂
  have hrot_eq : rot2D φ '' centeredOpenSquare L₁ = centeredOpenSquare L₁ := by
    have h1 := congrArg (euclidIsom (-θ₂) (rot2D (-θ₂) (-a₁)) '' ·) heq
    rw [euclidIsom_image_dirSquare, euclidIsom_image_dirSquare] at h1
    have ha0 : euclidIsom (-θ₂) (rot2D (-θ₂) (-a₁)) a₁ = (0, 0) := by
      unfold euclidIsom; ext <;> simp only [rot2D, Prod.fst_neg, Prod.snd_neg] <;> ring
    rw [ha0, neg_add_cancel] at h1
    have hL_id : dirSquare 0 (0, 0) L₁ = centeredOpenSquare L₁ := by
      unfold dirSquare; ext x; simp [euclidIsom, rot2D_zero]
    rw [hL_id] at h1; convert h1 using 1
    unfold dirSquare; ext x; simp [euclidIsom, φ, add_comm (-θ₂) θ₁, sub_eq_add_neg]
  have hcl : closure (centeredOpenSquare L₁) = Set.Icc (-L₁ / 2) (L₁ / 2) ×ˢ Set.Icc (-L₁ / 2) (L₁ / 2) := by
    unfold centeredOpenSquare; rw [closure_prod_eq, closure_Ioo (by linarith)]
  have hcorner : rot2D φ (L₁ / 2, L₁ / 2) ∈ Set.Icc (-L₁ / 2) (L₁ / 2) ×ˢ Set.Icc (-L₁ / 2) (L₁ / 2) := by
    change rot2DHomeomorph φ (L₁ / 2, L₁ / 2) ∈ Set.Icc (-L₁ / 2) (L₁ / 2) ×ˢ Set.Icc (-L₁ / 2) (L₁ / 2)
    rw [← hcl, ← hrot_eq, show rot2D φ '' centeredOpenSquare L₁ = rot2DHomeomorph φ '' centeredOpenSquare L₁ from rfl,
      ← (rot2DHomeomorph φ).image_closure]
    exact mem_image_of_mem _ (by rw [hcl]; exact ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩)
  simp only [rot2D, Set.mem_prod, Set.mem_Icc] at hcorner
  have h1 : |Real.cos φ - Real.sin φ| ≤ 1 := by
    rw [abs_le]; exact ⟨by nlinarith [hcorner.1.1], by nlinarith [hcorner.1.2]⟩
  have h2 : |Real.sin φ + Real.cos φ| ≤ 1 := by
    rw [abs_le]; exact ⟨by nlinarith [hcorner.2.1], by nlinarith [hcorner.2.2]⟩
  have hs1 : (Real.cos φ - Real.sin φ) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
  have hs2 : (Real.sin φ + Real.cos φ) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h2
  have hpy := Real.sin_sq_add_cos_sq φ
  nlinarith

theorem dirHDSchwinger_eq_of_dirSquare_eq (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    {θ₁ θ₂ : ℝ} {a₁ a₂ : ℝ × ℝ} {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (heq : dirSquare θ₁ a₁ L₁ = dirSquare θ₂ a₂ L₂) (n : ℕ) (f : Fin n → TestFnR2) :
    dirHDSchwinger m hm lam hlam θ₁ a₁ L₁ hL₁ n f = dirHDSchwinger m hm lam hlam θ₂ a₂ L₂ hL₂ n f := by
  obtain ⟨rfl, rfl, hsc⟩ := dirSquare_eq_classify hL₁ hL₂ heq
  have hrot_eq : ∀ (α β : ℝ), Real.cos α = Real.cos β → Real.sin α = Real.sin β →
      dirHDSchwinger m hm lam hlam α a₁ L₁ hL₁ n f = dirHDSchwinger m hm lam hlam β a₁ L₁ hL₁ n f := fun α β hc hs => by
    unfold dirHDSchwinger; congr 1; funext ω; refine Finset.prod_congr rfl fun i _ => ?_
    have hp : dirPullback α a₁ L₁ (f i) = dirPullback β a₁ L₁ (f i) := funext fun y => by
      unfold dirPullback unitToDirSquare euclidIsom rot2D; simp [hc, hs]
    unfold phiDirSquare; rw [phiDirUnit_congr hp]
  have hpy := Real.sin_sq_add_cos_sq (θ₁ - θ₂)
  rcases mul_eq_zero.mp hsc with hsin | hcos
  · have hc2 : Real.cos (θ₁ - θ₂) = 1 ∨ Real.cos (θ₁ - θ₂) = -1 := sq_eq_one_iff.mp (by nlinarith)
    rcases hc2 with hc1 | hc1
    · exact hrot_eq θ₁ θ₂ (by rw [show θ₁ = θ₂ + (θ₁ - θ₂) by ring, Real.cos_add, hc1, hsin]; ring)
        (by rw [show θ₁ = θ₂ + (θ₁ - θ₂) by ring, Real.sin_add, hc1, hsin]; ring)
    · rw [← dirHDSchwinger_add_half_pi m hm lam hlam θ₁ a₁ L₁ hL₁ n f,
        ← dirHDSchwinger_add_half_pi m hm lam hlam (θ₁ + Real.pi / 2) a₁ L₁ hL₁ n f]
      exact hrot_eq _ θ₂
        (by rw [add_assoc, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring, Real.cos_add_pi,
          show θ₁ = θ₂ + (θ₁ - θ₂) by ring, Real.cos_add, hc1, hsin]; ring)
        (by rw [add_assoc, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring, Real.sin_add_pi,
          show θ₁ = θ₂ + (θ₁ - θ₂) by ring, Real.sin_add, hc1, hsin]; ring)
  · have hs2 : Real.sin (θ₁ - θ₂) = 1 ∨ Real.sin (θ₁ - θ₂) = -1 := sq_eq_one_iff.mp (by nlinarith)
    rcases hs2 with hs1 | hs1
    · have hcos1 : Real.cos θ₁ = -Real.sin θ₂ := by
        rw [show θ₁ = θ₂ + (θ₁ - θ₂) by ring, Real.cos_add, hcos, hs1]; ring
      have hsin1 : Real.sin θ₁ = Real.cos θ₂ := by
        rw [show θ₁ = θ₂ + (θ₁ - θ₂) by ring, Real.sin_add, hcos, hs1]; ring
      rw [← dirHDSchwinger_add_half_pi m hm lam hlam θ₁ a₁ L₁ hL₁ n f,
        ← dirHDSchwinger_add_half_pi m hm lam hlam (θ₁ + Real.pi / 2) a₁ L₁ hL₁ n f,
        ← dirHDSchwinger_add_half_pi m hm lam hlam (θ₁ + Real.pi / 2 + Real.pi / 2) a₁ L₁ hL₁ n f]
      exact hrot_eq _ θ₂
        (by rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, add_assoc,
          show Real.pi / 2 + Real.pi / 2 = Real.pi by ring, Real.sin_add_pi, hsin1]; ring)
        (by rw [Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two, add_assoc,
          show Real.pi / 2 + Real.pi / 2 = Real.pi by ring, Real.cos_add_pi, hcos1]; ring)
    · have hcos1 : Real.cos θ₁ = Real.sin θ₂ := by
        rw [show θ₁ = θ₂ + (θ₁ - θ₂) by ring, Real.cos_add, hcos, hs1]; ring
      have hsin1 : Real.sin θ₁ = -Real.cos θ₂ := by
        rw [show θ₁ = θ₂ + (θ₁ - θ₂) by ring, Real.sin_add, hcos, hs1]; ring
      rw [← dirHDSchwinger_add_half_pi m hm lam hlam θ₁ a₁ L₁ hL₁ n f]
      exact hrot_eq _ θ₂
        (by rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, hsin1]; ring)
        (by rw [Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two, hcos1]; ring)

/-- **Canonical Set-Indexed Continuum Half-Dirichlet `φ⁴₂` Schwinger Function:**
depends ONLY on the geometric region `Ω : Set (ℝ × ℝ)` (for `IsDirSquare Ω`). -/
def dirHDSchwingerSet (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (Ω : Set (ℝ × ℝ)) (n : ℕ) (f : Fin n → TestFnR2) : ℝ :=
  if hΩ : IsDirSquare Ω then
    let θ := Classical.choose hΩ
    let a := Classical.choose (Classical.choose_spec hΩ)
    let L := Classical.choose (Classical.choose_spec (Classical.choose_spec hΩ))
    let hL := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hΩ))).1
    dirHDSchwinger m hm lam hlam θ a L hL n f
  else 0

theorem dirHDSchwingerSet_dirSquare (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (hL : 0 < L) (n : ℕ) (f : Fin n → TestFnR2) :
    dirHDSchwingerSet m hm lam hlam (dirSquare θ a L) n f =
      dirHDSchwinger m hm lam hlam θ a L hL n f := by
  have hΩ : IsDirSquare (dirSquare θ a L) := ⟨θ, a, L, hL, rfl⟩
  unfold dirHDSchwingerSet; rw [dif_pos hΩ]
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hΩ))
  exact dirHDSchwinger_eq_of_dirSquare_eq m hm lam hlam hspec.1 hL hspec.2.symm n f

/-- **Exact Set-Indexed `ISO(2) = ℝ² ⋊ SO(2)` Covariance:**
for EVERY `IsDirSquare Ω`, EVERY `θ : ℝ`, EVERY `a : ℝ × ℝ`, and EVERY `f : Fin n → TestFnR2`,
`dirHDSchwingerSet m hm lam hlam (euclidIsom θ a '' Ω) n (fun i => (f i).euclidAct θ a) = dirHDSchwingerSet m hm lam hlam Ω n f`. -/
theorem dirHDSchwingerSet_euclidAct (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (θ : ℝ) (a : ℝ × ℝ) {Ω : Set (ℝ × ℝ)} (hΩ : IsDirSquare Ω) (n : ℕ) (f : Fin n → TestFnR2) :
    dirHDSchwingerSet m hm lam hlam (euclidIsom θ a '' Ω) n (fun i => (f i).euclidAct θ a) =
      dirHDSchwingerSet m hm lam hlam Ω n f := by
  obtain ⟨θ₀, a₀, L, hL, rfl⟩ := hΩ
  rw [euclidIsom_image_dirSquare, dirHDSchwingerSet_dirSquare, dirHDSchwingerSet_dirSquare]
  exact dirHDSchwinger_euclidAct m hm lam hlam θ θ₀ a a₀ L hL n f

theorem dirHDSchwingerSet_zero (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsDirSquare Ω) (f : Fin 0 → TestFnR2) :
    dirHDSchwingerSet m hm lam hlam Ω 0 f = 1 := by
  obtain ⟨θ, a, L, hL, rfl⟩ := hΩ
  rw [dirHDSchwingerSet_dirSquare]; exact dirHDSchwinger_zero m hm lam hlam θ a L hL f

theorem dirHDSchwingerSet_perm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsDirSquare Ω) {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → TestFnR2) :
    dirHDSchwingerSet m hm lam hlam Ω n (f ∘ σ) = dirHDSchwingerSet m hm lam hlam Ω n f := by
  obtain ⟨θ, a, L, hL, rfl⟩ := hΩ
  rw [dirHDSchwingerSet_dirSquare, dirHDSchwingerSet_dirSquare]
  exact dirHDSchwinger_perm m hm lam hlam θ a L hL σ f

theorem dirHDSchwingerSet_update_sub (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsDirSquare Ω) {n : ℕ} (f : Fin n → TestFnR2)
    (i₀ : Fin n) (g h : TestFnR2) :
    dirHDSchwingerSet m hm lam hlam Ω n (Function.update f i₀ (g - h)) =
      dirHDSchwingerSet m hm lam hlam Ω n (Function.update f i₀ g) -
        dirHDSchwingerSet m hm lam hlam Ω n (Function.update f i₀ h) := by
  obtain ⟨θ, a, L, hL, rfl⟩ := hΩ
  rw [dirHDSchwingerSet_dirSquare, dirHDSchwingerSet_dirSquare, dirHDSchwingerSet_dirSquare]
  exact dirHDSchwinger_update_sub m hm lam hlam θ a L hL f i₀ g h

end

end SymmetryPhysics.QFT2D.Phi42D
