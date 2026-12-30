/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDWightmanEnergy
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDWightmanTubeGeom

/-!
# `ISO(2)` Angular-Harmonic Vectors and Exact Polar Identity

Provides the disk-supported `ISO(2)` harmonic-analysis foundation for the unconditional proof of the
relativistic spectral condition `H ≥ |P|` on `DirHDOSHilbertC`:

1. **Disk-Supported Polynomials & Continuous Rotation Orbits (`DiskTestFnR2`, `DiskPolyR2`,
   `diskPolyShiftVec`, `continuous_diskPolyShiftVec`):**
   proves strong continuity of `θ ↦ dirHDOSMkC (τ_{(c, 0)} (R_θ P₀))` for every disk-supported
   polynomial `P₀` (`0 < r < c`).
2. **Angular-Harmonic Vectors & Exact `ISO(2)` Polar Identity (`angularHarmonicVec`,
   `angularHarmonicVec_inner_transfer_space`):**
   proves that the `k`-th angular harmonic `u_k = (2 π)⁻¹ ∫₀^{2π} e^{-i k θ} u(θ) dθ` satisfies
   `⟪u_k, T_t U_a^ℂ u_k⟫_ℂ = (((2 c + t) - i a) / R)^(2 k) * ⟪u_k, T_{R - 2 c} u_k⟫_ℂ`
   for all `t > 0`, `a ∈ ℝ`, where `R = √((2 c + t)² + a²) > 2 c`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

/-! ### 1. Disk-Supported Polynomials & Strong Continuity of Rotation Orbits -/

/-- Smooth test function supported inside the open Euclidean disk `euclidOpenDisk r`. -/
@[ext]
structure DiskTestFnR2 (r : ℝ) where
  fn : TestFnR2
  diskSupp : ∀ x : ℝ × ℝ, x ∉ euclidOpenDisk r → fn.toFun x = 0

namespace DiskTestFnR2

def rotate {r : ℝ} (θ : ℝ) (f : DiskTestFnR2 r) : DiskTestFnR2 r where
  fn := f.fn.rotate θ
  diskSupp := fun x hx => f.diskSupp (rot2D (-θ) x) fun hmem => hx (by
    change x.1 ^ 2 + x.2 ^ 2 < r ^ 2; rw [← rot2D_sq_norm (-θ) x]; exact hmem)

/-- Translates a disk-supported test function (`r < c`) to `(c, 0)`, landing in `PosTestFnR2`. -/
def toPosTestFnR2 {r c : ℝ} (hr : 0 < r) (hrc : r < c) (f : DiskTestFnR2 r) : PosTestFnR2 where
  fn := f.fn.translate (c, 0)
  posSupp := fun x hx => by
    simp only [TestFnR2.translate_toFun, sub_zero]
    refine f.diskSupp (x.1 - c, x.2) fun hmem => ?_
    change (x.1 - c) ^ 2 + x.2 ^ 2 < r ^ 2 at hmem
    nlinarith [sq_nonneg x.2]

end DiskTestFnR2

/-- Finite real linear combinations of monomials of disk-supported test functions. -/
abbrev DiskPolyR2 (r : ℝ) := (List (DiskTestFnR2 r)) →₀ ℝ

def diskPolyToPosPoly {r c : ℝ} (hr : 0 < r) (hrc : r < c) (θ : ℝ) (P₀ : DiskPolyR2 r) : PosPolyR2 :=
  Finsupp.mapDomain (List.map fun f : DiskTestFnR2 r => (f.rotate θ).toPosTestFnR2 hr hrc) P₀

section AngularHarmonics

variable {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
variable (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)

/-- Complexified OS Hilbert vector `u(θ) = dirHDOSMkC (τ_{(c, 0)} (R_θ P₀))`. -/
def diskPolyShiftVec {r c : ℝ} (hr : 0 < r) (hrc : r < c) (P₀ : DiskPolyR2 r) (θ : ℝ) :
    DirHDOSHilbertC m hm lam hlam hMB :=
  dirHDOSMkC m hm lam hlam hMB (diskPolyToPosPoly hr hrc θ P₀)

lemma diskPolyShiftVec_periodic {r c : ℝ} (hr : 0 < r) (hrc : r < c) (P₀ : DiskPolyR2 r) :
    Function.Periodic (diskPolyShiftVec hMB hr hrc P₀) (2 * Real.pi) := fun θ => by
  unfold diskPolyShiftVec diskPolyToPosPoly; congr 1
  refine Finsupp.mapDomain_congr fun l _ => List.map_congr_left fun f _ => ?_
  ext x; simp only [DiskTestFnR2.toPosTestFnR2, DiskTestFnR2.rotate, TestFnR2.translate_toFun,
    TestFnR2.rotate_toFun]; congr 1
  have hcos : Real.cos (-(θ + 2 * Real.pi)) = Real.cos (-θ) := by
    rw [show -(θ + 2 * Real.pi) = -θ - 2 * Real.pi by ring, Real.cos_sub_two_pi]
  have hsin : Real.sin (-(θ + 2 * Real.pi)) = Real.sin (-θ) := by
    rw [show -(θ + 2 * Real.pi) = -θ - 2 * Real.pi by ring, Real.sin_sub_two_pi]
  ext <;> simp only [rot2D, hcos, hsin]

private lemma tendsto_rotate_supNorm (f : TestFnR2) (θ₀ : ℝ) :
    Tendsto (fun θ : ℝ => (f.rotate θ - f.rotate θ₀).supNorm) (𝓝 θ₀) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let R : ℝ := 2 * (f.suppRadius : ℝ) + 1
  have hK : IsCompact (Metric.closedBall (0 : ℝ × ℝ) (2 * R)) := isCompact_closedBall _ _
  have huc : UniformContinuousOn f.toFun (Metric.closedBall (0 : ℝ × ℝ) (2 * R)) :=
    hK.uniformContinuousOn_of_continuous f.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / 2) (half_pos hε)
  have hrot_cont : Continuous (fun θ : ℝ => (Real.cos (-θ), Real.sin (-θ))) := by fun_prop
  obtain ⟨η, hη, hη_cs⟩ := Metric.continuousAt_iff.mp (hrot_cont.continuousAt (x := θ₀))
    (δ / (4 * R + 1)) (div_pos hδ (by dsimp only [R]; positivity))
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds θ₀ hη) fun θ hθ => ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (TestFnR2.supNorm_nonneg _)]
  refine (TestFnR2.supNorm_le _ fun x => ?_).trans_lt (half_lt_self hε)
  simp only [TestFnR2.sub_toFun, TestFnR2.rotate_toFun]
  by_cases hx : ‖x‖ ≤ R
  · have hnorm_rot (α : ℝ) : ‖rot2D (-α) x‖ ≤ 2 * R := (rot2D_norm_le (-α) x).trans (by linarith)
    have hm1 : rot2D (-θ) x ∈ Metric.closedBall (0 : ℝ × ℝ) (2 * R) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hnorm_rot θ
    have hm2 : rot2D (-θ₀) x ∈ Metric.closedBall (0 : ℝ × ℝ) (2 * R) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hnorm_rot θ₀
    have hcs := hη_cs hθ
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hcs
    have hdist : dist (rot2D (-θ) x) (rot2D (-θ₀) x) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      have hx1 : |x.1| ≤ R := (le_max_left |x.1| |x.2|).trans (by simpa [Prod.norm_def] using hx)
      have hx2 : |x.2| ≤ R := (le_max_right |x.1| |x.2|).trans (by simpa [Prod.norm_def] using hx)
      have hb : 2 * R * (δ / (4 * R + 1)) < δ := by
        rw [mul_div_assoc', div_lt_iff₀ (by dsimp only [R]; positivity)]
        nlinarith [show (0 : ℝ) < R by dsimp only [R]; positivity]
      constructor
      · have h1 : |(Real.cos (-θ) * x.1 - Real.sin (-θ) * x.2) - (Real.cos (-θ₀) * x.1 - Real.sin (-θ₀) * x.2)| =
            |(Real.cos (-θ) - Real.cos (-θ₀)) * x.1 - (Real.sin (-θ) - Real.sin (-θ₀)) * x.2| := by congr 1; ring
        rw [rot2D, rot2D, h1]
        calc _ ≤ |Real.cos (-θ) - Real.cos (-θ₀)| * |x.1| + |Real.sin (-θ) - Real.sin (-θ₀)| * |x.2| := by
              rw [← abs_mul, ← abs_mul]
              exact abs_sub ((Real.cos (-θ) - Real.cos (-θ₀)) * x.1) ((Real.sin (-θ) - Real.sin (-θ₀)) * x.2)
          _ ≤ (δ / (4 * R + 1)) * R + (δ / (4 * R + 1)) * R :=
              add_le_add (mul_le_mul hcs.1.le hx1 (abs_nonneg _) (by dsimp only [R]; positivity))
                (mul_le_mul hcs.2.le hx2 (abs_nonneg _) (by dsimp only [R]; positivity))
          _ = 2 * R * (δ / (4 * R + 1)) := by ring
          _ < δ := hb
      · have h2 : |(Real.sin (-θ) * x.1 + Real.cos (-θ) * x.2) - (Real.sin (-θ₀) * x.1 + Real.cos (-θ₀) * x.2)| =
            |(Real.sin (-θ) - Real.sin (-θ₀)) * x.1 + (Real.cos (-θ) - Real.cos (-θ₀)) * x.2| := by congr 1; ring
        rw [rot2D, rot2D, h2]
        calc _ ≤ |Real.sin (-θ) - Real.sin (-θ₀)| * |x.1| + |Real.cos (-θ) - Real.cos (-θ₀)| * |x.2| := by
              rw [← abs_mul, ← abs_mul]
              exact abs_add_le ((Real.sin (-θ) - Real.sin (-θ₀)) * x.1) ((Real.cos (-θ) - Real.cos (-θ₀)) * x.2)
          _ ≤ (δ / (4 * R + 1)) * R + (δ / (4 * R + 1)) * R :=
              add_le_add (mul_le_mul hcs.2.le hx1 (abs_nonneg _) (by dsimp only [R]; positivity))
                (mul_le_mul hcs.1.le hx2 (abs_nonneg _) (by dsimp only [R]; positivity))
          _ = 2 * R * (δ / (4 * R + 1)) := by ring
          _ < δ := hb
    exact (hδ_uc _ hm1 _ hm2 hdist).le
  · push Not at hx
    have hzero (α : ℝ) : f.toFun (rot2D (-α) x) = 0 := by
      refine f.eq_zero_of_suppRadius_le ?_
      have hsq : (rot2D (-α) x).1 ^ 2 + (rot2D (-α) x).2 ^ 2 = x.1 ^ 2 + x.2 ^ 2 := rot2D_sq_norm (-α) x
      have hx_le : ‖x‖ ^ 2 ≤ x.1 ^ 2 + x.2 ^ 2 := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        rcases le_total |x.1| |x.2| with h | h
        · rw [max_eq_right h, sq_abs]; nlinarith [sq_nonneg x.1]
        · rw [max_eq_left h, sq_abs]; nlinarith [sq_nonneg x.2]
      have hmax : (rot2D (-α) x).1 ^ 2 + (rot2D (-α) x).2 ^ 2 ≤
          2 * (max |(rot2D (-α) x).1| |(rot2D (-α) x).2|) ^ 2 := by
        have h1 : |(rot2D (-α) x).1| ≤ max |(rot2D (-α) x).1| |(rot2D (-α) x).2| := le_max_left _ _
        have h2 : |(rot2D (-α) x).2| ≤ max |(rot2D (-α) x).1| |(rot2D (-α) x).2| := le_max_right _ _
        nlinarith [sq_abs (rot2D (-α) x).1, sq_abs (rot2D (-α) x).2,
          abs_nonneg (rot2D (-α) x).1, abs_nonneg (rot2D (-α) x).2]
      by_contra hlt; push Not at hlt
      have hsr : 2 * (f.suppRadius : ℝ) < ‖x‖ := lt_trans (by dsimp only [R]; linarith) hx
      have h1 : (max |(rot2D (-α) x).1| |(rot2D (-α) x).2|) ^ 2 < (f.suppRadius : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hlt (le_trans (abs_nonneg _) (le_max_left _ _)) two_ne_zero
      nlinarith [Nat.cast_nonneg (α := ℝ) f.suppRadius]
    rw [hzero θ, hzero θ₀, sub_self, abs_zero]; positivity

private lemma testFnR2_supNorm_rotate (θ : ℝ) (f : TestFnR2) : (f.rotate θ).supNorm = f.supNorm := by
  unfold TestFnR2.supNorm
  congr 1; ext y; constructor
  · rintro ⟨x, rfl⟩; exact ⟨rot2D (-θ) x, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨rot2D θ x, by simp [rot2D_neg_rot2D]⟩

private lemma diskTest_supportedIn {r c : ℝ} (hr : 0 < r) (hrc : r < c) (f : DiskTestFnR2 r) (θ : ℝ)
    (R : ℕ) (hR : r + c < (R : ℝ)) :
    ((f.rotate θ).toPosTestFnR2 hr hrc).fn.SupportedIn R ∧
    ((f.rotate θ).toPosTestFnR2 hr hrc).fn.reflect1.SupportedIn R := by
  have hdisk (y : ℝ × ℝ) (hy : r ^ 2 ≤ (y.1 - c) ^ 2 + y.2 ^ 2) :
      ((f.rotate θ).toPosTestFnR2 hr hrc).fn.toFun y = 0 := by
    simp only [DiskTestFnR2.toPosTestFnR2, DiskTestFnR2.rotate, TestFnR2.translate_toFun,
      TestFnR2.rotate_toFun, sub_zero]
    refine f.diskSupp _ fun hmem => ?_
    change (rot2D (-θ) (y.1 - c, y.2)).1 ^ 2 + (rot2D (-θ) (y.1 - c, y.2)).2 ^ 2 < r ^ 2 at hmem
    rw [rot2D_sq_norm] at hmem; linarith
  refine ⟨fun x hx => hdisk x ?_, fun x hx => ?_⟩
  · rcases hx with h | h | h | h <;> nlinarith [sq_nonneg x.2, sq_nonneg (x.1 - c)]
  · simp only [TestFnR2.reflect1_toFun]
    refine hdisk (-x.1, x.2) ?_
    rcases hx with h | h | h | h <;> nlinarith [sq_nonneg x.2, sq_nonneg (-x.1 - c)]

private lemma tendsto_diskList_schwinger (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)
    {r c : ℝ} (hr : 0 < r) (hrc : r < c) (l₁ l₂ : List (DiskTestFnR2 r)) (θ₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ => dirHDInfListSchwinger m hm lam hlam
        ((l₁.map fun f => ((f.rotate p.1).toPosTestFnR2 hr hrc).fn.reflect1) ++
          (l₂.map fun f => ((f.rotate p.2).toPosTestFnR2 hr hrc).fn)))
      (𝓝 (θ₀, θ₀))
      (𝓝 (dirHDInfListSchwinger m hm lam hlam
        ((l₁.map fun f => ((f.rotate θ₀).toPosTestFnR2 hr hrc).fn.reflect1) ++
          (l₂.map fun f => ((f.rotate θ₀).toPosTestFnR2 hr hrc).fn)))) := by
  obtain ⟨R, hR⟩ := exists_nat_gt (r + c)
  let L (p : ℝ × ℝ) : List TestFnR2 :=
    (l₁.map fun f => ((f.rotate p.1).toPosTestFnR2 hr hrc).fn.reflect1) ++
    (l₂.map fun f => ((f.rotate p.2).toPosTestFnR2 hr hrc).fn)
  have hlen (p : ℝ × ℝ) : (L p).length = l₁.length + l₂.length := by simp [L]
  let g (p : ℝ × ℝ) : Fin (l₁.length + l₂.length) → TestFnR2 := fun i => (L p).get (finCongr (hlen p).symm i)
  have hcast (p : ℝ × ℝ) : dirHDInfListSchwinger m hm lam hlam (L p) =
      dirHDInfSchwinger m hm lam hlam (l₁.length + l₂.length) (g p) :=
    dirHDInfSchwinger_cast (hlen p) m hm lam hlam _ _ fun i => by simp [g]
  change Tendsto (fun p : ℝ × ℝ => dirHDInfListSchwinger m hm lam hlam (L p))
    (𝓝 (θ₀, θ₀)) (𝓝 (dirHDInfListSchwinger m hm lam hlam (L (θ₀, θ₀))))
  simp_rw [hcast]
  let M : ℝ := ∑ i : Fin (l₁.length + l₂.length), (g (θ₀, θ₀) i).supNorm
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => (g (θ₀, θ₀) i).supNorm_nonneg
  have hg_supp (p : ℝ × ℝ) (i : Fin (l₁.length + l₂.length)) : (g p i).SupportedIn R := by
    dsimp only [g, L]; simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
    by_cases hi : i.1 < l₁.length
    · rw [List.getElem_append_left (by simp [hi])]; simp only [List.getElem_map]
      exact (diskTest_supportedIn hr hrc _ p.1 R hR).2
    · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_map, List.getElem_map]
      exact (diskTest_supportedIn hr hrc _ p.2 R hR).1
  have hg_norm (p : ℝ × ℝ) (i : Fin (l₁.length + l₂.length)) : (g p i).supNorm = (g (θ₀, θ₀) i).supNorm := by
    dsimp only [g, L]; simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
    by_cases hi : i.1 < l₁.length
    · rw [List.getElem_append_left (by simp [hi]), List.getElem_append_left (by simp [hi])]
      simp only [List.getElem_map, DiskTestFnR2.toPosTestFnR2, DiskTestFnR2.rotate,
        TestFnR2.supNorm_reflect1, TestFnR2.supNorm_translate, testFnR2_supNorm_rotate]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.getElem_map, DiskTestFnR2.toPosTestFnR2, DiskTestFnR2.rotate,
        TestFnR2.supNorm_translate, testFnR2_supNorm_rotate]
  have hg_leM (p : ℝ × ℝ) (i : Fin (l₁.length + l₂.length)) : (g p i).supNorm ≤ M := by
    rw [hg_norm p i]
    exact Finset.single_le_sum (f := fun j => (g (θ₀, θ₀) j).supNorm) (fun j _ => (g (θ₀, θ₀) j).supNorm_nonneg) (Finset.mem_univ i)
  have hdiff_t (i : Fin (l₁.length + l₂.length)) :
      Tendsto (fun p : ℝ × ℝ => (g p i - g (θ₀, θ₀) i).supNorm) (𝓝 (θ₀, θ₀)) (𝓝 0) := by
    by_cases hi : i.1 < l₁.length
    · have hgp (p : ℝ × ℝ) : g p i = ((l₁[i.1].fn.rotate p.1).translate (c, 0)).reflect1 := by
        dsimp only [g, L]; simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
        rw [List.getElem_append_left (by simp [hi])]; simp [DiskTestFnR2.toPosTestFnR2, DiskTestFnR2.rotate]
      have heq (p : ℝ × ℝ) : (g p i - g (θ₀, θ₀) i).supNorm =
          (l₁[i.1].fn.rotate p.1 - l₁[i.1].fn.rotate θ₀).supNorm := by
        rw [hgp p, hgp (θ₀, θ₀)]
        have h1 : ((l₁[i.1].fn.rotate p.1).translate (c, 0)).reflect1 -
            ((l₁[i.1].fn.rotate θ₀).translate (c, 0)).reflect1 =
            ((l₁[i.1].fn.rotate p.1 - l₁[i.1].fn.rotate θ₀).translate (c, 0)).reflect1 := by ext x; simp
        rw [h1, TestFnR2.supNorm_reflect1, TestFnR2.supNorm_translate]
      simp_rw [heq]; exact (tendsto_rotate_supNorm l₁[i.1].fn θ₀).comp (continuous_fst.tendsto (θ₀, θ₀))
    · have hgp (p : ℝ × ℝ) : g p i = (l₂[i.1 - l₁.length].fn.rotate p.2).translate (c, 0) := by
        dsimp only [g, L]; simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
        rw [List.getElem_append_right (by simp; omega)]; simp [DiskTestFnR2.toPosTestFnR2, DiskTestFnR2.rotate]
      have heq (p : ℝ × ℝ) : (g p i - g (θ₀, θ₀) i).supNorm =
          (l₂[i.1 - l₁.length].fn.rotate p.2 - l₂[i.1 - l₁.length].fn.rotate θ₀).supNorm := by
        rw [hgp p, hgp (θ₀, θ₀)]
        have h1 : (l₂[i.1 - l₁.length].fn.rotate p.2).translate (c, 0) -
            (l₂[i.1 - l₁.length].fn.rotate θ₀).translate (c, 0) =
            (l₂[i.1 - l₁.length].fn.rotate p.2 - l₂[i.1 - l₁.length].fn.rotate θ₀).translate (c, 0) := by ext x; simp
        rw [h1, TestFnR2.supNorm_translate]
      simp_rw [heq]; exact (tendsto_rotate_supNorm l₂[i.1 - l₁.length].fn θ₀).comp (continuous_snd.tendsto (θ₀, θ₀))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let C := dirHDInfSchwinger m hm lam hlam (l₁.length + l₂.length) (fun _ => TestFnR2.smoothBumpR2 R) *
    M ^ (l₁.length + l₂.length - 1)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => by
    simpa [Real.norm_eq_abs, C] using dirHDInfSchwinger_sub_abs_le hMB (g p) (g (θ₀, θ₀))
      (hg_supp p) (hg_supp (θ₀, θ₀)) hM (hg_leM p) (hg_leM (θ₀, θ₀))) ?_
  simpa using (tendsto_finsetSum Finset.univ fun i _ => hdiff_t i).const_mul C

private lemma tendsto_diskPoly_bilin (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)
    {r c : ℝ} (hr : 0 < r) (hrc : r < c) (P₀ : DiskPolyR2 r) (θ₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ => dirHDInfOSBilinFun m hm lam hlam
        (diskPolyToPosPoly hr hrc p.1 P₀) (diskPolyToPosPoly hr hrc p.2 P₀))
      (𝓝 (θ₀, θ₀))
      (𝓝 (dirHDInfOSBilinFun m hm lam hlam
        (diskPolyToPosPoly hr hrc θ₀ P₀) (diskPolyToPosPoly hr hrc θ₀ P₀))) := by
  have hexp (p : ℝ × ℝ) : dirHDInfOSBilinFun m hm lam hlam
      (diskPolyToPosPoly hr hrc p.1 P₀) (diskPolyToPosPoly hr hrc p.2 P₀) =
      ∑ l₁ ∈ P₀.support, ∑ l₂ ∈ P₀.support, P₀ l₁ * P₀ l₂ *
        dirHDInfListSchwinger m hm lam hlam
          ((l₁.map fun f => ((f.rotate p.1).toPosTestFnR2 hr hrc).fn.reflect1) ++
            (l₂.map fun f => ((f.rotate p.2).toPosTestFnR2 hr hrc).fn)) := by
    unfold dirHDInfOSBilinFun diskPolyToPosPoly
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    dsimp only; rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
    refine Finset.sum_congr rfl fun l₂ _ => ?_
    dsimp only; congr 1; simp [List.map_map, Function.comp_def]
  simp_rw [hexp]; rw [hexp (θ₀, θ₀)]
  exact tendsto_finsetSum P₀.support fun l₁ _ => tendsto_finsetSum P₀.support fun l₂ _ =>
    (tendsto_diskList_schwinger hMB hr hrc l₁ l₂ θ₀).const_mul (P₀ l₁ * P₀ l₂)

/-- Strong continuity of `θ ↦ diskPolyShiftVec hMB hr hrc P₀ θ` on `ℝ`. -/
theorem continuous_diskPolyShiftVec {r c : ℝ} (hr : 0 < r) (hrc : r < c) (P₀ : DiskPolyR2 r) :
    Continuous (diskPolyShiftVec hMB hr hrc P₀) := by
  have hreal : Continuous (fun θ : ℝ => dirHDOSMk m hm lam hlam hMB (diskPolyToPosPoly hr hrc θ P₀)) := by
    rw [continuous_iff_continuousAt]; intro θ₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hbilin := tendsto_diskPoly_bilin hMB hr hrc P₀ θ₀
    have hpair1 : Tendsto (fun θ : ℝ => (θ, θ)) (𝓝 θ₀) (𝓝 (θ₀, θ₀)) :=
      (continuous_id.prodMk continuous_id).continuousAt
    have hpair2 : Tendsto (fun θ : ℝ => (θ, θ₀)) (𝓝 θ₀) (𝓝 (θ₀, θ₀)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hdiag := hbilin.comp hpair1
    have hcross := hbilin.comp hpair2
    have hsq : ∀ θ : ℝ, ‖dirHDOSMk m hm lam hlam hMB (diskPolyToPosPoly hr hrc θ P₀) -
        dirHDOSMk m hm lam hlam hMB (diskPolyToPosPoly hr hrc θ₀ P₀)‖ ^ 2 =
        dirHDInfOSBilinFun m hm lam hlam (diskPolyToPosPoly hr hrc θ P₀) (diskPolyToPosPoly hr hrc θ P₀) -
        2 * dirHDInfOSBilinFun m hm lam hlam (diskPolyToPosPoly hr hrc θ P₀) (diskPolyToPosPoly hr hrc θ₀ P₀) +
        dirHDInfOSBilinFun m hm lam hlam (diskPolyToPosPoly hr hrc θ₀ P₀) (diskPolyToPosPoly hr hrc θ₀ P₀) := fun θ => by
      rw [norm_sub_sq_real, dirHDOSMk_norm_sq, dirHDOSMk_norm_sq, dirHDOSMk_inner]
    have hsq_t : Tendsto (fun θ : ℝ => ‖dirHDOSMk m hm lam hlam hMB (diskPolyToPosPoly hr hrc θ P₀) -
        dirHDOSMk m hm lam hlam hMB (diskPolyToPosPoly hr hrc θ₀ P₀)‖ ^ 2) (𝓝 θ₀) (𝓝 0) := by
      simp_rw [hsq]
      set a := dirHDInfOSBilinFun m hm lam hlam (diskPolyToPosPoly hr hrc θ₀ P₀) (diskPolyToPosPoly hr hrc θ₀ P₀)
      have ha0 : a - 2 * a + a = 0 := by ring
      have h1 := (hdiag.sub (hcross.const_mul 2)).add (tendsto_const_nhds (x := a))
      rwa [ha0] at h1
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_t
  exact HilbertComplexification.ofReal.continuous.comp hreal

/-! ### 3. Angular-Harmonic Vectors & Exact `ISO(2)` Polar Identity -/

/-- `k`-th `SO(2)` angular-harmonic vector `u_k = (2 π)⁻¹ ∫₀^{2π} e^{-i k θ} u(θ) dθ`. -/
def angularHarmonicVec {r c : ℝ} (hr : 0 < r) (hrc : r < c) (P₀ : DiskPolyR2 r) (k : ℤ) :
    DirHDOSHilbertC m hm lam hlam hMB :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) • ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (-I * (k : ℂ) * (θ : ℂ)) • diskPolyShiftVec hMB hr hrc P₀ θ

private lemma dirHDInfListSchwinger_map_rotate (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)
    (θ : ℝ) (L : List TestFnR2) :
    dirHDInfListSchwinger m hm lam hlam (L.map (TestFnR2.rotate θ)) =
      dirHDInfListSchwinger m hm lam hlam L := by
  unfold dirHDInfListSchwinger
  rw [dirHDInfSchwinger_cast (List.length_map _) m hm lam hlam _ (fun i => (L.get i).rotate θ) (fun i => by simp)]
  exact dirHDInfSchwinger_rotate hMB θ L.length (fun i => L.get i)

/-- Pointwise `ISO(2)` polar-coordinate identity for disk-supported shift orbits. -/
lemma diskPolyShiftVec_inner_polar {r c : ℝ} (hr : 0 < r) (hrc : r < c) (P₀ : DiskPolyR2 r)
    (θ₁ θ₂ : ℝ) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    let R := Real.sqrt ((2 * c + t) ^ 2 + a ^ 2)
    let φ := Complex.arg (((2 * c + t : ℝ) : ℂ) + I * (a : ℂ))
    have hR : 0 ≤ R - 2 * c := by
      have _hc : 0 < c := hr.trans hrc
      have h1 : 2 * c ≤ Real.sqrt ((2 * c + t) ^ 2 + a ^ 2) :=
        calc 2 * c = Real.sqrt ((2 * c) ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ ≤ Real.sqrt ((2 * c + t) ^ 2 + a ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
      dsimp only [R]; linarith
    ⟪diskPolyShiftVec hMB hr hrc P₀ θ₁,
      (dirHDTransferSemigroupC m hm lam hlam hMB).op t ht.le
        (dirHDSpaceUnitaryC m hm lam hlam hMB a (diskPolyShiftVec hMB hr hrc P₀ θ₂))⟫_ℂ =
    ⟪diskPolyShiftVec hMB hr hrc P₀ (θ₁ + φ),
      (dirHDTransferSemigroupC m hm lam hlam hMB).op (R - 2 * c) hR
        (diskPolyShiftVec hMB hr hrc P₀ (θ₂ - φ))⟫_ℂ := by
  intro R φ hR
  have hc : 0 < c := hr.trans hrc
  have hnorm_z : ‖((2 * c + t : ℝ) : ℂ) + I * (a : ℂ)‖ = R := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [R, sq]
  have hcos : R * Real.cos φ = 2 * c + t := by
    have h := Complex.cos_arg (x := ((2 * c + t : ℝ) : ℂ) + I * (a : ℂ)) (by
      intro h0; have := congr_arg Complex.re h0; simp at this; linarith)
    rw [hnorm_z] at h
    have hRpos : 0 < R := by dsimp only [R]; positivity
    have hre : (((2 * c + t : ℝ) : ℂ) + I * (a : ℂ)).re = 2 * c + t := by simp
    rw [hre] at h; field_simp [hRpos.ne'] at h; linarith
  have hsin : R * Real.sin φ = a := by
    have h := Complex.sin_arg (((2 * c + t : ℝ) : ℂ) + I * (a : ℂ))
    rw [hnorm_z] at h
    have hRpos : 0 < R := by dsimp only [R]; positivity
    have him : (((2 * c + t : ℝ) : ℂ) + I * (a : ℂ)).im = a := by simp
    rw [him] at h; field_simp [hRpos.ne'] at h; linarith
  have hLHS : ⟪diskPolyShiftVec hMB hr hrc P₀ θ₁,
      (dirHDTransferSemigroupC m hm lam hlam hMB).op t ht.le
        (dirHDSpaceUnitaryC m hm lam hlam hMB a (diskPolyShiftVec hMB hr hrc P₀ θ₂))⟫_ℂ =
      (dirHDInfOSBilinFun m hm lam hlam (diskPolyToPosPoly hr hrc θ₁ P₀)
        (posPolyTimeShift t ht.le (posPolySpaceShift a (diskPolyToPosPoly hr hrc θ₂ P₀))) : ℂ) := by
    change ⟪dirHDOSMkC m hm lam hlam hMB _,
      HilbertComplexification.complexifyCLM (dirHDTransferCLM m hm lam hlam hMB t ht.le)
        (HilbertComplexification.complexifyCLM (dirHDSpaceCLM m hm lam hlam hMB a)
          (HilbertComplexification.ofReal (dirHDOSMk m hm lam hlam hMB _)))⟫_ℂ = _
    rw [HilbertComplexification.complexifyCLM_ofReal, dirHDSpaceCLM_mk,
      HilbertComplexification.complexifyCLM_ofReal, dirHDTransferCLM_mk, ← dirHDOSMkC, dirHDOSMkC_inner]
  have hRHS : ⟪diskPolyShiftVec hMB hr hrc P₀ (θ₁ + φ),
      (dirHDTransferSemigroupC m hm lam hlam hMB).op (R - 2 * c) hR
        (diskPolyShiftVec hMB hr hrc P₀ (θ₂ - φ))⟫_ℂ =
      (dirHDInfOSBilinFun m hm lam hlam (diskPolyToPosPoly hr hrc (θ₁ + φ) P₀)
        (posPolyTimeShift (R - 2 * c) hR (diskPolyToPosPoly hr hrc (θ₂ - φ) P₀)) : ℂ) := by
    change ⟪dirHDOSMkC m hm lam hlam hMB _,
      HilbertComplexification.complexifyCLM (dirHDTransferCLM m hm lam hlam hMB (R - 2 * c) hR)
        (HilbertComplexification.ofReal (dirHDOSMk m hm lam hlam hMB _))⟫_ℂ = _
    rw [HilbertComplexification.complexifyCLM_ofReal, dirHDTransferCLM_mk, ← dirHDOSMkC, dirHDOSMkC_inner]
  rw [hLHS, hRHS]; congr 1
  unfold dirHDInfOSBilinFun diskPolyToPosPoly posPolyTimeShift posPolySpaceShift
  simp only [Finsupp.lmapDomain_apply]
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add]),
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  dsimp only
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring),
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring),
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring),
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring),
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  dsimp only; congr 1
  rw [← dirHDInfListSchwinger_map_translate hMB (c, 0),
    ← dirHDInfListSchwinger_map_rotate hMB (-φ),
    ← dirHDInfListSchwinger_map_translate hMB (-c, 0)]
  congr 1; simp only [List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun f _ => ?_
    ext x; simp only [Function.comp_apply, TestFnR2.translate_toFun, TestFnR2.rotate_toFun,
      TestFnR2.reflect1_toFun, DiskTestFnR2.toPosTestFnR2, DiskTestFnR2.rotate, neg_neg]
    congr 1
    have h1 : (-((rot2D φ (x.1 - -c, x.2 - 0)).1 - c) - c, (rot2D φ (x.1 - -c, x.2 - 0)).2 - 0 - 0) =
        rot2D (-φ) (-x.1 - c, x.2 - 0) := by
      ext <;> simp only [rot2D, Real.cos_neg, Real.sin_neg] <;> ring
    rw [h1, ← rot2D_add]; congr 1; ring
  · refine List.map_congr_left fun f _ => ?_
    ext x; simp only [Function.comp_apply, TestFnR2.translate_toFun, TestFnR2.rotate_toFun,
      PosTestFnR2.translateTime, PosTestFnR2.translateSpace, DiskTestFnR2.toPosTestFnR2,
      DiskTestFnR2.rotate, neg_neg]
    congr 1
    have h2 : ((rot2D φ (x.1 - -c, x.2 - 0)).1 - c - t - 0 - c, (rot2D φ (x.1 - -c, x.2 - 0)).2 - 0 - 0 - a - 0) =
        rot2D φ (x.1 - (R - 2 * c) - c, x.2 - 0) := by
      ext
      · simp only [rot2D]; linear_combination hcos
      · simp only [rot2D]; linear_combination hsin
    rw [h2, ← rot2D_add]; congr 1
    · ring
    · simp

/-- **Exact `ISO(2)` Angular-Harmonic Polar Identity:**
for every `k : ℤ`, `t > 0`, and `a : ℝ`, letting `R = √((2 c + t)² + a²) > 2 c`:
`⟪u_k, T_t U_a^ℂ u_k⟫_ℂ = (((2 c + t) - i a) / R)^(2 k) * ⟪u_k, T_{R - 2 c} u_k⟫_ℂ`. -/
theorem angularHarmonicVec_inner_transfer_space {r c : ℝ} (hr : 0 < r) (hrc : r < c)
    (P₀ : DiskPolyR2 r) (k : ℤ) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    let R := Real.sqrt ((2 * c + t) ^ 2 + a ^ 2)
    have hR : 0 ≤ R - 2 * c := by
      have _hc : 0 < c := hr.trans hrc
      have h1 : 2 * c ≤ Real.sqrt ((2 * c + t) ^ 2 + a ^ 2) :=
        calc 2 * c = Real.sqrt ((2 * c) ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ ≤ Real.sqrt ((2 * c + t) ^ 2 + a ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
      dsimp only [R]; linarith
    ⟪angularHarmonicVec hMB hr hrc P₀ k,
      (dirHDTransferSemigroupC m hm lam hlam hMB).op t ht.le
        (dirHDSpaceUnitaryC m hm lam hlam hMB a (angularHarmonicVec hMB hr hrc P₀ k))⟫_ℂ =
    ((((2 * c + t : ℝ) : ℂ) - I * (a : ℂ)) / (R : ℂ)) ^ (2 * k) *
      ⟪angularHarmonicVec hMB hr hrc P₀ k,
        (dirHDTransferSemigroupC m hm lam hlam hMB).op (R - 2 * c) hR
          (angularHarmonicVec hMB hr hrc P₀ k)⟫_ℂ := by
  intro R hR
  have hc : 0 < c := hr.trans hrc
  set φ : ℝ := Complex.arg (((2 * c + t : ℝ) : ℂ) + I * (a : ℂ))
  have hnorm_z : ‖((2 * c + t : ℝ) : ℂ) + I * (a : ℂ)‖ = R := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [R, sq]
  have hRpos : 0 < R := by dsimp only [R]; positivity
  have hcos : R * Real.cos φ = 2 * c + t := by
    have h := Complex.cos_arg (x := ((2 * c + t : ℝ) : ℂ) + I * (a : ℂ)) (by
      intro h0; have := congr_arg Complex.re h0; simp at this; linarith)
    rw [hnorm_z] at h; have hre : (((2 * c + t : ℝ) : ℂ) + I * (a : ℂ)).re = 2 * c + t := by simp
    rw [hre] at h; field_simp [hRpos.ne'] at h; linarith
  have hsin : R * Real.sin φ = a := by
    have h := Complex.sin_arg (((2 * c + t : ℝ) : ℂ) + I * (a : ℂ))
    rw [hnorm_z] at h; have him : (((2 * c + t : ℝ) : ℂ) + I * (a : ℂ)).im = a := by simp
    rw [him] at h; field_simp [hRpos.ne'] at h; linarith
  have hexp_phi : Complex.exp (-I * (φ : ℂ)) = (((2 * c + t : ℝ) : ℂ) - I * (a : ℂ)) / (R : ℂ) := by
    rw [show -I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
    have hcc : (R : ℂ) * (Real.cos φ : ℂ) = ((2 * c + t : ℝ) : ℂ) := by exact_mod_cast hcos
    have hsc : (R : ℂ) * (Real.sin φ : ℂ) = (a : ℂ) := by exact_mod_cast hsin
    field_simp [hRne]; linear_combination hcc - I * hsc
  let u := diskPolyShiftVec hMB hr hrc P₀
  have hu_cont : Continuous u := continuous_diskPolyShiftVec hMB hr hrc P₀
  let f : ℝ → DirHDOSHilbertC m hm lam hlam hMB := fun θ => Complex.exp (-I * (k : ℂ) * (θ : ℂ)) • u θ
  have hf_cont : Continuous f :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul hu_cont
  have hf_per : Function.Periodic f (2 * Real.pi) := fun θ => by
    dsimp only [f, u]; rw [diskPolyShiftVec_periodic hMB hr hrc P₀ θ]
    congr 1; rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    have h1 : Complex.exp (-I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show -I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-k)
    rw [h1, mul_one]
  have hshift_int (δ : ℝ) : (∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ + δ)) = ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
    rw [intervalIntegral.integral_comp_add_right f δ, zero_add, add_comm (2 * Real.pi) δ]
    simpa using hf_per.intervalIntegral_add_eq δ 0
  have hvec_shift (δ : ℝ) :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-I * (k : ℂ) * (θ : ℂ)) • u (θ + δ)) =
      Complex.exp (I * (k : ℂ) * (δ : ℂ)) • ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
    rw [← hshift_int δ, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only [f]; rw [smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
  have hbilin_int (A : DirHDOSHilbertC m hm lam hlam hMB →L[ℂ] DirHDOSHilbertC m hm lam hlam hMB)
      (g₁ g₂ : ℝ → DirHDOSHilbertC m hm lam hlam hMB) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
      ⟪∫ θ₁ in (0 : ℝ)..(2 * Real.pi), g₁ θ₁, A (∫ θ₂ in (0 : ℝ)..(2 * Real.pi), g₂ θ₂)⟫_ℂ =
      ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ⟪g₁ θ₁, A (g₂ θ₂)⟫_ℂ := by
    rw [← A.intervalIntegral_comp_comm (hg₂.intervalIntegrable _ _)]
    have hinner_right (v : DirHDOSHilbertC m hm lam hlam hMB) :
        ⟪v, ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), A (g₂ θ₂)⟫_ℂ =
        ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ⟪v, A (g₂ θ₂)⟫_ℂ :=
      ((innerSL ℂ v).intervalIntegral_comp_comm ((A.continuous.comp hg₂).intervalIntegrable _ _)).symm
    rw [← inner_conj_symm]
    have hL := ((innerSL ℂ (∫ θ₂ in (0 : ℝ)..(2 * Real.pi), A (g₂ θ₂))).intervalIntegral_comp_comm
      (hg₁.intervalIntegrable (μ := volume) (0 : ℝ) (2 * Real.pi))).symm
    change starRingEnd ℂ ((innerSL ℂ (∫ θ₂ in (0 : ℝ)..(2 * Real.pi), A (g₂ θ₂)))
      (∫ θ₁ in (0 : ℝ)..(2 * Real.pi), g₁ θ₁)) = _
    rw [hL]
    have hC := (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      (((innerSL ℂ (∫ θ₂ in (0 : ℝ)..(2 * Real.pi), A (g₂ θ₂))).continuous.comp hg₁).intervalIntegrable
        (μ := volume) (0 : ℝ) (2 * Real.pi))).symm
    simp only [Function.comp_apply] at hC
    change Complex.conjCLE.toContinuousLinearMap _ = _
    rw [hC]
    refine intervalIntegral.integral_congr fun θ₁ _ => ?_
    change starRingEnd ℂ ⟪∫ θ₂ in (0 : ℝ)..(2 * Real.pi), A (g₂ θ₂), g₁ θ₁⟫_ℂ = _
    rw [inner_conj_symm, hinner_right]
  let A₁ : DirHDOSHilbertC m hm lam hlam hMB →L[ℂ] DirHDOSHilbertC m hm lam hlam hMB :=
    ((dirHDTransferSemigroupC m hm lam hlam hMB).op t ht.le).comp
      (dirHDSpaceUnitaryC m hm lam hlam hMB a).toLinearIsometry.toContinuousLinearMap
  let A₂ : DirHDOSHilbertC m hm lam hlam hMB →L[ℂ] DirHDOSHilbertC m hm lam hlam hMB :=
    (dirHDTransferSemigroupC m hm lam hlam hMB).op (R - 2 * c) hR
  change ⟪((2 * Real.pi : ℝ)⁻¹ : ℂ) • ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ,
      A₁ (((2 * Real.pi : ℝ)⁻¹ : ℂ) • ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ)⟫_ℂ =
    ((((2 * c + t : ℝ) : ℂ) - I * (a : ℂ)) / (R : ℂ)) ^ (2 * k) *
    ⟪((2 * Real.pi : ℝ)⁻¹ : ℂ) • ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ,
      A₂ (((2 * Real.pi : ℝ)⁻¹ : ℂ) • ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ)⟫_ℂ
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    hbilin_int A₁ f f hf_cont hf_cont]
  have hpt_eq : (∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ⟪f θ₁, A₁ (f θ₂)⟫_ℂ) =
      ⟪∫ θ₁ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-I * (k : ℂ) * (θ₁ : ℂ)) • u (θ₁ + φ),
        A₂ (∫ θ₂ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-I * (k : ℂ) * (θ₂ : ℂ)) • u (θ₂ + (-φ)))⟫_ℂ := by
    let g₁ : ℝ → DirHDOSHilbertC m hm lam hlam hMB := fun θ => Complex.exp (-I * (k : ℂ) * (θ : ℂ)) • u (θ + φ)
    let g₂ : ℝ → DirHDOSHilbertC m hm lam hlam hMB := fun θ => Complex.exp (-I * (k : ℂ) * (θ : ℂ)) • u (θ + (-φ))
    have hg₁ : Continuous g₁ :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
        (hu_cont.comp (continuous_id.add continuous_const))
    have hg₂ : Continuous g₂ :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
        (hu_cont.comp (continuous_id.add continuous_const))
    change _ = ⟪∫ θ₁ in (0 : ℝ)..(2 * Real.pi), g₁ θ₁, A₂ (∫ θ₂ in (0 : ℝ)..(2 * Real.pi), g₂ θ₂)⟫_ℂ
    rw [hbilin_int A₂ g₁ g₂ hg₁ hg₂]
    refine intervalIntegral.integral_congr fun θ₁ _ => intervalIntegral.integral_congr fun θ₂ _ => ?_
    dsimp only [f, g₁, g₂, A₁, A₂, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [map_smul, map_smul, map_smul, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    have hpol := diskPolyShiftVec_inner_polar hMB hr hrc P₀ θ₁ θ₂ ht a
    simpa [u, R, φ, sub_eq_add_neg] using congr_arg (fun z => starRingEnd ℂ (Complex.exp (-I * (k : ℂ) * (θ₁ : ℂ))) *
      (Complex.exp (-I * (k : ℂ) * (θ₂ : ℂ)) * z)) hpol
  rw [hpt_eq, hvec_shift φ, hvec_shift (-φ), map_smul, inner_smul_left, inner_smul_right]
  have hstar_exp : starRingEnd ℂ (Complex.exp (I * (k : ℂ) * (φ : ℂ))) = Complex.exp (-I * (k : ℂ) * (φ : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
  have hneg_exp : Complex.exp (I * (k : ℂ) * ((-φ : ℝ) : ℂ)) = Complex.exp (-I * (k : ℂ) * (φ : ℂ)) := by
    congr 1; push_cast; ring
  rw [hstar_exp, hneg_exp, ← hexp_phi]
  have hpow : Complex.exp (-I * (φ : ℂ)) ^ (2 * k) =
      Complex.exp (-I * (k : ℂ) * (φ : ℂ)) * Complex.exp (-I * (k : ℂ) * (φ : ℂ)) := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hpow]; ring

end AngularHarmonics

end

end SymmetryPhysics.QFT2D.Phi42D

