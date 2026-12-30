/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.ChessTileGFF
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.U4Identity

/-!
# Unit-Cell Embedding and Pairwise-Orthogonal Free-GFF Bound for `(-Δ + m²) g`

Proves the unit-cell support and reflection-symmetry properties of `unitCellEmbed L f`,
the Fourier translation covariance of reflected chessboard tiles, and the `k`-independent
pairwise-orthogonal free-GFF cell-product bound `gff_prod_chessTile_massiveLap_le` for
`h = g.massiveLap m`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Indicator of `torusEmbed L f` on `unitSquare` so support vanishes outside `innerCell L (0, 0)` on all of `ℝ²`. -/
def unitCellEmbed (L : ℕ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := unitSquare.indicator (torusEmbed L f)

theorem unitCellEmbed_props {k : ℕ} (hk : 1 ≤ k) {f : TestFnR2}
    (hf_supp : ∀ x, x ∉ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4) → f.toFun x = 0)
    (hf_sym1 : ∀ x, f.toFun (1 - x.1, x.2) = f.toFun x) (hf_sym2 : ∀ x, f.toFun (x.1, 1 - x.2) = f.toFun x) :
    let L : ℕ := 2 ^ k; let u := unitCellEmbed L f.toFun
    Measurable u ∧ (∀ y, |u y| ≤ f.supNorm) ∧
    (∀ y, y ∉ innerCell L (⟨0, Nat.one_le_two_pow⟩, ⟨0, Nat.one_le_two_pow⟩) → u y = 0) ∧
    (∀ y ∈ unitSquare, ((L : ℝ))⁻¹ < y.1 → u y = 0) ∧ (∀ y ∈ unitSquare, ((L : ℝ))⁻¹ < y.2 → u y = 0) ∧
    (∀ y : ℝ × ℝ, 0 ≤ y.1 → y.1 ≤ ((L : ℝ))⁻¹ → 0 ≤ y.2 → y.2 ≤ ((L : ℝ))⁻¹ → u (((L : ℝ))⁻¹ - y.1, y.2) = u y) ∧
    (∀ y : ℝ × ℝ, 0 ≤ y.1 → y.1 ≤ ((L : ℝ))⁻¹ → 0 ≤ y.2 → y.2 ≤ ((L : ℝ))⁻¹ → u (y.1, ((L : ℝ))⁻¹ - y.2) = u y) := by
  intro L u
  have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hk : 2 ^ 1 ≤ 2 ^ k)
  have hLp : (0 : ℝ) < (L : ℝ) := by linarith
  have h1L : ((L : ℝ))⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hLp (by norm_num)]; linarith
  have h34 : (3 / 4 : ℝ) / (L : ℝ) < ((L : ℝ))⁻¹ := by rw [div_lt_iff₀ hLp, inv_mul_cancel₀ hLp.ne']; norm_num
  have hsupp : ∀ y, y ∉ innerCell L (⟨0, Nat.one_le_two_pow⟩, ⟨0, Nat.one_le_two_pow⟩) → u y = 0 := fun y hy => by
    unfold u unitCellEmbed; by_cases hyu : y ∈ unitSquare
    · rw [Set.indicator_of_mem hyu]; unfold torusEmbed; refine hf_supp _ fun hm => hy ?_
      simp only [Set.mem_prod, Set.mem_Icc] at hm hyu
      simp only [innerCell, Nat.cast_zero, zero_add, Set.mem_prod, Set.mem_Icc]
      by_cases h1 : y.1 ≤ 1 / 2
      · by_cases h2 : y.2 ≤ 1 / 2
        · simp only [h1, h2, ↓reduceIte] at hm
          exact ⟨⟨(div_le_iff₀ hLp).mpr (by linarith [hm.1.1]), (le_div_iff₀ hLp).mpr (by linarith [hm.1.2])⟩,
                 ⟨(div_le_iff₀ hLp).mpr (by linarith [hm.2.1]), (le_div_iff₀ hLp).mpr (by linarith [hm.2.2])⟩⟩
        · simp only [h1, h2, ↓reduceIte] at hm; exfalso; nlinarith [hyu.2.2, hm.2.1]
      · simp only [h1, ↓reduceIte] at hm; exfalso; nlinarith [hyu.1.2, hm.1.1]
    · exact Set.indicator_of_notMem hyu _
  refine ⟨(measurable_torusEmbed L f.measurable).indicator measurableSet_unitSquare, fun y => by
      unfold u unitCellEmbed; by_cases hy : y ∈ unitSquare
      · rw [Set.indicator_of_mem hy]; exact abs_torusEmbed_le L f.abs_le_supNorm y
      · rw [Set.indicator_of_notMem hy, abs_zero]; exact f.supNorm_nonneg,
    hsupp, fun y _ hy => hsupp y fun hm => by
      simp only [innerCell, Nat.cast_zero, zero_add, Set.mem_prod, Set.mem_Icc] at hm; linarith [hm.1.2],
    fun y _ hy => hsupp y fun hm => by
      simp only [innerCell, Nat.cast_zero, zero_add, Set.mem_prod, Set.mem_Icc] at hm; linarith [hm.2.2],
    fun y hy10 hy1L hy20 hy2L => by
      unfold u unitCellEmbed
      rw [Set.indicator_of_mem (show (((L : ℝ))⁻¹ - y.1, y.2) ∈ unitSquare from ⟨⟨by linarith, by linarith⟩, ⟨hy20, by linarith⟩⟩),
        Set.indicator_of_mem (show y ∈ unitSquare from ⟨⟨hy10, by linarith⟩, ⟨hy20, by linarith⟩⟩)]; unfold torusEmbed; dsimp only
      rw [if_pos (by linarith), if_pos (by linarith), if_pos (by linarith),
        show (L : ℝ) * ((L : ℝ)⁻¹ - y.1) = 1 - (L : ℝ) * y.1 by field_simp [hLp.ne']]; exact hf_sym1 ((L : ℝ) * y.1, (L : ℝ) * y.2),
    fun y hy10 hy1L hy20 hy2L => by
      unfold u unitCellEmbed
      rw [Set.indicator_of_mem (show (y.1, ((L : ℝ))⁻¹ - y.2) ∈ unitSquare from ⟨⟨hy10, by linarith⟩, ⟨by linarith, by linarith⟩⟩),
        Set.indicator_of_mem (show y ∈ unitSquare from ⟨⟨hy10, by linarith⟩, ⟨hy20, by linarith⟩⟩)]; unfold torusEmbed; dsimp only
      rw [if_pos (by linarith), if_pos (by linarith), if_pos (by linarith),
        show (L : ℝ) * ((L : ℝ)⁻¹ - y.2) = 1 - (L : ℝ) * y.2 by field_simp [hLp.ne']]; exact hf_sym2 ((L : ℝ) * y.1, (L : ℝ) * y.2)⟩

theorem massiveLap_eq_zero_outside {m : ℝ} {f : TestFnR2}
    (hf : ∀ x, x ∉ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4) → f.toFun x = 0) :
    ∀ x, x ∉ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4) → (f.massiveLap m).toFun x = 0 := by
  have hdd : ∀ (v : ℝ × ℝ) {g : TestFnR2}, (∀ x, x ∉ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4) → g.toFun x = 0) →
      ∀ x, x ∉ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4) → (g.dirDeriv v).toFun x = 0 := fun v g hg x hx => by
    have hopen : IsOpen (Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4))ᶜ := (isClosed_Icc.prod isClosed_Icc).isOpen_compl
    have h0 : g.toFun =ᶠ[𝓝 x] fun _ => (0 : ℝ) := Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz => hg z hz
    change fderiv ℝ g.toFun x v = 0; rw [h0.fderiv_eq, fderiv_const_apply]; rfl
  intro x hx
  change -((f.partial1.partial1).toFun x + (f.partial2.partial2).toFun x) + m ^ 2 * f.toFun x = 0
  dsimp only [TestFnR2.partial1, TestFnR2.partial2]
  rw [hdd (1, 0) (hdd (1, 0) hf) x hx, hdd (0, 1) (hdd (0, 1) hf) x hx, hf x hx]; ring

theorem massiveLap_symm {m : ℝ} {f : TestFnR2}
    (hs1 : ∀ x, f.toFun (1 - x.1, x.2) = f.toFun x) (hs2 : ∀ x, f.toFun (x.1, 1 - x.2) = f.toFun x) :
    (∀ x, (f.massiveLap m).toFun (1 - x.1, x.2) = (f.massiveLap m).toFun x) ∧
    (∀ x, (f.massiveLap m).toFun (x.1, 1 - x.2) = (f.massiveLap m).toFun x) := by
  have hp1_s1 : ∀ {g : TestFnR2} (s : ℝ), (∀ x, g.toFun (1 - x.1, x.2) = s * g.toFun x) →
      ∀ x, g.partial1.toFun (1 - x.1, x.2) = (-s) * g.partial1.toFun x := fun {g} s hg x => by
    have hcomp := (g.hasDerivAt_fst (1 - x.1, x.2)).comp x.1 ((hasDerivAt_const x.1 (1 : ℝ)).sub (hasDerivAt_id x.1))
    have huniq := (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t => (hg (t, x.2)).symm)).unique ((g.hasDerivAt_fst x).const_mul s)
    linarith
  have hp2_s1 : ∀ {g : TestFnR2}, (∀ x, g.toFun (1 - x.1, x.2) = g.toFun x) →
      ∀ x, g.partial2.toFun (1 - x.1, x.2) = g.partial2.toFun x := fun {g} hg x =>
    ((g.hasDerivAt_snd (1 - x.1, x.2)).congr_of_eventuallyEq (Eventually.of_forall fun t => (hg (x.1, t)).symm)).unique (g.hasDerivAt_snd x)
  have hp2_s2 : ∀ {g : TestFnR2} (s : ℝ), (∀ x, g.toFun (x.1, 1 - x.2) = s * g.toFun x) →
      ∀ x, g.partial2.toFun (x.1, 1 - x.2) = (-s) * g.partial2.toFun x := fun {g} s hg x => by
    have hcomp := (g.hasDerivAt_snd (x.1, 1 - x.2)).comp x.2 ((hasDerivAt_const x.2 (1 : ℝ)).sub (hasDerivAt_id x.2))
    have huniq := (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t => (hg (x.1, t)).symm)).unique ((g.hasDerivAt_snd x).const_mul s)
    linarith
  have hp1_s2 : ∀ {g : TestFnR2}, (∀ x, g.toFun (x.1, 1 - x.2) = g.toFun x) →
      ∀ x, g.partial1.toFun (x.1, 1 - x.2) = g.partial1.toFun x := fun {g} hg x =>
    ((g.hasDerivAt_fst (x.1, 1 - x.2)).congr_of_eventuallyEq (Eventually.of_forall fun t => (hg (t, x.2)).symm)).unique (g.hasDerivAt_fst x)
  constructor <;> intro x <;> change -(_ + _) + m ^ 2 * _ = -(_ + _) + m ^ 2 * _
  · rw [hp1_s1 (-1) (hp1_s1 1 (fun y => by rw [one_mul]; exact hs1 y)) x, hp2_s1 (hp2_s1 hs1) x, hs1 x]; ring
  · rw [hp1_s2 (hp1_s2 hs2) x, hp2_s2 (-1) (hp2_s2 1 (fun y => by rw [one_mul]; exact hs2 y)) x, hs2 x]; ring

private lemma fourierBasis2D_add (q : ℤ × ℤ) (x τ : ℝ × ℝ) :
    let θ := 2 * Real.pi * ((q.1 : ℝ) * τ.1 + (q.2 : ℝ) * τ.2)
    fourierBasis2D q (x.1 + τ.1, x.2 + τ.2) =
      if isPosMode2D q then Real.cos θ * fourierBasis2D q x - Real.sin θ * fourierBasis2D (-q) x
      else if isPosMode2D (-q) then Real.cos θ * fourierBasis2D q x - Real.sin θ * fourierBasis2D (-q) x
      else fourierBasis2D q x := by
  intro θ
  rcases isPosMode2D_trichotomy q with ⟨rfl, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, fourierBasis2D]
  · simp only [h1, ↓reduceIte]; unfold fourierBasis2D
    simp only [h1, h2, neg_neg, ↓reduceIte]
    rw [show 2 * Real.pi * ((q.1 : ℝ) * (x.1 + τ.1) + (q.2 : ℝ) * (x.2 + τ.2)) =
        2 * Real.pi * ((q.1 : ℝ) * x.1 + (q.2 : ℝ) * x.2) + θ by dsimp [θ]; ring, Real.cos_add]; ring
  · simp only [h1, h2, ↓reduceIte]; unfold fourierBasis2D
    simp only [h1, h2, ↓reduceIte]
    have hθ : 2 * Real.pi * (((-q).1 : ℝ) * τ.1 + ((-q).2 : ℝ) * τ.2) = -θ := by dsimp [θ]; push_cast; ring
    rw [show 2 * Real.pi * (((-q).1 : ℝ) * (x.1 + τ.1) + ((-q).2 : ℝ) * (x.2 + τ.2)) =
        2 * Real.pi * (((-q).1 : ℝ) * x.1 + ((-q).2 : ℝ) * x.2) + (-θ) by rw [← hθ]; ring,
      Real.sin_add, Real.cos_neg, Real.sin_neg]; ring

private lemma fourierCoeff2D_fractSub {u : ℝ × ℝ → ℝ} (hu_m : Measurable u) {M : ℝ} (hM : 0 ≤ M)
    (hu_bd : ∀ y ∈ unitSquare, |u y| ≤ M) (τ : ℝ × ℝ) (q : ℤ × ℤ) :
    let θ := 2 * Real.pi * ((q.1 : ℝ) * τ.1 + (q.2 : ℝ) * τ.2)
    fourierCoeff2D (fun y => u (fractPt (y.1 - τ.1, y.2 - τ.2))) q =
      if isPosMode2D q ∨ isPosMode2D (-q) then
        Real.cos θ * fourierCoeff2D u q - Real.sin θ * fourierCoeff2D u (-q)
      else fourierCoeff2D u q := by
  intro θ
  have hi_m : Measurable (fun y : ℝ × ℝ => u (fractPt (y.1 - τ.1, y.2 - τ.2)) * fourierBasis2D q y) :=
    (hu_m.comp (measurable_fractPt.comp ((measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const)))).mul
      (continuous_fourierBasis2D q).measurable
  have hi_int : IntegrableOn (fun y : ℝ × ℝ => u (fractPt (y.1 - τ.1, y.2 - τ.2)) * fourierBasis2D q y) unitSquare volume :=
    (integrableOn_const (C := M * Real.sqrt 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono' hi_m.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hu_bd _ (fractPt_mem_unitSquare _)) (abs_fourierBasis2D_le q y) (abs_nonneg _) hM)
  have hrew : fourierCoeff2D (fun y => u (fractPt (y.1 - τ.1, y.2 - τ.2))) q =
      ∫ x in unitSquare, u x * fourierBasis2D q (x.1 + τ.1, x.2 + τ.2) := by
    unfold fourierCoeff2D; rw [← integral_unitSquare_fractAdd τ hi_int]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_unitSquare, ae_openUnitSquare] with x hx hopen
    have hcomp : fractPt (Int.fract (x.1 + τ.1) - τ.1, Int.fract (x.2 + τ.2) - τ.2) = x := by
      unfold fractPt; ext <;> dsimp
      · rw [show Int.fract (x.1 + τ.1) - τ.1 = x.1 + ((-⌊x.1 + τ.1⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
          Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hx.1.1, hopen.1⟩]
      · rw [show Int.fract (x.2 + τ.2) - τ.2 = x.2 + ((-⌊x.2 + τ.2⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
          Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hx.2.1, hopen.2⟩]
    change u (fractPt (Int.fract (x.1 + τ.1) - τ.1, Int.fract (x.2 + τ.2) - τ.2)) * fourierBasis2D q (fractPt (x.1 + τ.1, x.2 + τ.2)) = _
    rw [hcomp, fourierBasis2D_fractPt]
  have hiq : ∀ r : ℤ × ℤ, IntegrableOn (fun x => u x * fourierBasis2D r x) unitSquare volume := fun r =>
    (integrableOn_const (C := M * Real.sqrt 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      (hu_m.mul (continuous_fourierBasis2D r).measurable).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hu_bd x hx) (abs_fourierBasis2D_le r x) (abs_nonneg _) hM)
  rw [hrew]; simp_rw [fourierBasis2D_add q _ τ]
  rcases isPosMode2D_trichotomy q with ⟨rfl, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, fourierCoeff2D]
  · simp only [h1, true_or, ↓reduceIte]
    rw [show (fun x => u x * (Real.cos θ * fourierBasis2D q x - Real.sin θ * fourierBasis2D (-q) x)) =
        fun x => Real.cos θ * (u x * fourierBasis2D q x) - Real.sin θ * (u x * fourierBasis2D (-q) x) from funext fun _ => by ring,
      integral_sub ((hiq q).const_mul _) ((hiq (-q)).const_mul _), integral_const_mul, integral_const_mul]; rfl
  · simp only [h1, h2, or_true, ↓reduceIte]
    rw [show (fun x => u x * (Real.cos θ * fourierBasis2D q x - Real.sin θ * fourierBasis2D (-q) x)) =
        fun x => Real.cos θ * (u x * fourierBasis2D q x) - Real.sin θ * (u x * fourierBasis2D (-q) x) from funext fun _ => by ring,
      integral_sub ((hiq q).const_mul _) ((hiq (-q)).const_mul _), integral_const_mul, integral_const_mul]; rfl

private lemma fourierPartialSum_fractSub (N : ℕ) {u : ℝ × ℝ → ℝ} (hu_m : Measurable u) {M : ℝ} (hM : 0 ≤ M)
    (hu_bd : ∀ y ∈ unitSquare, |u y| ≤ M) (τ y : ℝ × ℝ) :
    fourierPartialSum N (fun z => u (fractPt (z.1 - τ.1, z.2 - τ.2))) y =
      fourierPartialSum N u (fractPt (y.1 - τ.1, y.2 - τ.2)) := by
  let w : ℝ × ℝ → ℝ := fun z => u (fractPt (z.1 - τ.1, z.2 - τ.2))
  have hneg_mem : ∀ q ∈ box2D N, -q ∈ box2D N := fun ⟨a, b⟩ hq => by
    simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨show -(N : ℤ) ≤ -a by omega, show -a ≤ (N : ℤ) by omega⟩, ⟨show -(N : ℤ) ≤ -b by omega, show -b ≤ (N : ℤ) by omega⟩⟩
  have h2 : ∀ f : ℤ × ℤ → ℝ, 2 * ∑ q ∈ box2D N, f q = ∑ q ∈ box2D N, (f q + f (-q)) := fun f => by
    rw [Finset.sum_add_distrib, two_mul]; congr 1
    exact (Finset.sum_nbij (fun q => -q) hneg_mem (fun _ _ _ _ h => neg_inj.mp h)
      (fun q hq => ⟨-q, hneg_mem q hq, neg_neg q⟩) (fun _ _ => rfl)).symm
  suffices h : 2 * fourierPartialSum N w y = 2 * fourierPartialSum N u (fractPt (y.1 - τ.1, y.2 - τ.2)) by linarith
  unfold fourierPartialSum; rw [h2, h2]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hc1 := fourierCoeff2D_fractSub hu_m hM hu_bd τ q
  have hc2 := fourierCoeff2D_fractSub hu_m hM hu_bd τ (-q)
  have hb1 : fourierBasis2D q (fractPt (y.1 - τ.1, y.2 - τ.2)) = fourierBasis2D q (y.1 + (-τ).1, y.2 + (-τ).2) := by
    rw [fourierBasis2D_fractPt]; rfl
  have hb2 : fourierBasis2D (-q) (fractPt (y.1 - τ.1, y.2 - τ.2)) = fourierBasis2D (-q) (y.1 + (-τ).1, y.2 + (-τ).2) := by
    rw [fourierBasis2D_fractPt]; rfl
  rw [hb1, hb2, fourierBasis2D_add q y (-τ), fourierBasis2D_add (-q) y (-τ)]
  dsimp only [w]; rw [hc1, hc2]
  have hθ1 : 2 * Real.pi * (((-q).1 : ℝ) * τ.1 + ((-q).2 : ℝ) * τ.2) = -(2 * Real.pi * ((q.1 : ℝ) * τ.1 + (q.2 : ℝ) * τ.2)) := by
    rcases q with ⟨a, b⟩; dsimp; push_cast; ring
  have hθ2 : 2 * Real.pi * ((q.1 : ℝ) * (-τ).1 + (q.2 : ℝ) * (-τ).2) = -(2 * Real.pi * ((q.1 : ℝ) * τ.1 + (q.2 : ℝ) * τ.2)) := by
    rcases τ with ⟨t₁, t₂⟩; dsimp; ring
  have hθ3 : 2 * Real.pi * (((-q).1 : ℝ) * (-τ).1 + ((-q).2 : ℝ) * (-τ).2) = 2 * Real.pi * ((q.1 : ℝ) * τ.1 + (q.2 : ℝ) * τ.2) := by
    rcases q with ⟨a, b⟩; rcases τ with ⟨t₁, t₂⟩; dsimp; push_cast; ring
  rcases isPosMode2D_trichotomy q with ⟨rfl, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1]
  · simp only [h1, h2, neg_neg, true_or, or_true, ↓reduceIte, hθ1, hθ2, hθ3, Real.cos_neg, Real.sin_neg]; ring
  · simp only [h1, h2, neg_neg, true_or, or_true, ↓reduceIte, hθ1, hθ2, hθ3, Real.cos_neg, Real.sin_neg]; ring

/-- **Pairwise-Orthogonal Free-GFF Cell-Product Bound for `h = g.massiveLap m`:**
for every `k ≥ 3`, `m > 0`, and `g : TestFnR2` supported in `[1/4, 3/4]²` and reflection-symmetric
about `(1/2, 1/2)`, the `8`-th moment product of `L² * φ(chessTile k (unitCellEmbed L h) i j)`
across all `(2^k)²` cells is bounded by `((8 * ⟨g, h⟩_{L²}) ^ 4) ^ ((2^k)²)`. -/
theorem gff_prod_chessTile_massiveLap_le {k : ℕ} (hk3 : 3 ≤ k) {m : ℝ} (hm : 0 < m)
    {g : TestFnR2} (hg_supp : ∀ x, x ∉ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4) → g.toFun x = 0)
    (hg_sym1 : ∀ x, g.toFun (1 - x.1, x.2) = g.toFun x) (hg_sym2 : ∀ x, g.toFun (x.1, 1 - x.2) = g.toFun x)
    (W : Fin (2 ^ k) → Fin (2 ^ k) → GFFSample → ℝ)
    (hW_meas : ∀ i j, Measurable (W i j))
    (hW_ae : ∀ i j, W i j =ᵐ[torusGFFMeasure (2 ^ k) Nat.one_le_two_pow m hm]
      (wickSmearedLimit (torusMass (2 ^ k) m) (torusMass_pos Nat.one_le_two_pow hm) le_rfl
        (measurable_chessTile k (unitCellEmbed_props (by omega : 1 ≤ k) (massiveLap_eq_zero_outside hg_supp)
          (massiveLap_symm hg_sym1 hg_sym2).1 (massiveLap_symm hg_sym1 hg_sym2).2).1 i j)
        (g.massiveLap m).supNorm_nonneg
        (fun y _ => abs_chessTile_le k (g.massiveLap m).supNorm_nonneg
          (fun z _ => (unitCellEmbed_props (by omega : 1 ≤ k) (massiveLap_eq_zero_outside hg_supp)
            (massiveLap_symm hg_sym1 hg_sym2).1 (massiveLap_symm hg_sym1 hg_sym2).2).2.1 z) i j y) : GFFSample → ℝ)) :
    ∫⁻ ω, ∏ i : Fin (2 ^ k), ∏ j : Fin (2 ^ k),
      ENNReal.ofReal ((((2 ^ k : ℕ) : ℝ) ^ 2 * W i j ω) ^ 8)
      ∂torusGFFMeasure (2 ^ k) Nat.one_le_two_pow m hm ≤
      ENNReal.ofReal (((8 * TestFnR2.l2Inner g (g.massiveLap m)) ^ 4) ^ ((2 ^ k) ^ 2)) := by
  let L : ℕ := 2 ^ k; have hL : 1 ≤ L := Nat.one_le_two_pow; have hL4 : 2 * 1 + 2 ≤ L := by have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3; omega
  let mL : ℝ := torusMass L m; have hmL : 0 < mL := torusMass_pos hL hm
  let μ := torusGFFMeasure L hL m hm; let cL : ℝ := (L : ℝ) ^ 2; let h := g.massiveLap m
  have hg1 : g.SupportedIn 1 := fun x hx => hg_supp x fun hm => by simp only [Set.mem_prod, Set.mem_Icc] at hm; simp only [Nat.cast_one] at hx; rcases hx with h | h | h | h <;> linarith [hm.1.1, hm.1.2, hm.2.1, hm.2.2]
  have hh_supp := massiveLap_eq_zero_outside (m := m) hg_supp; have hh_sym := massiveLap_symm (m := m) hg_sym1 hg_sym2
  have hp_g := unitCellEmbed_props (k := k) (by omega) hg_supp hg_sym1 hg_sym2
  have hp_h := unitCellEmbed_props (k := k) (by omega) hh_supp hh_sym.1 hh_sym.2
  let ug := unitCellEmbed L g.toFun; let uh := unitCellEmbed L h.toFun
  let wg : Fin L × Fin L → ℝ × ℝ → ℝ := fun c => chessTile k ug c.1 c.2
  let vh : Fin L × Fin L → ℝ × ℝ → ℝ := fun c => chessTile k uh c.1 c.2
  have hwg_m : ∀ c, Measurable (wg c) := fun c => measurable_chessTile k hp_g.1 c.1 c.2
  have hvh_m : ∀ c, Measurable (vh c) := fun c => measurable_chessTile k hp_h.1 c.1 c.2
  have hvh_bd : ∀ c, ∀ y ∈ unitSquare, |vh c y| ≤ h.supNorm := fun c y _ => abs_chessTile_le k h.supNorm_nonneg (fun z _ => hp_h.2.1 z) c.1 c.2 y
  let τ : Fin L × Fin L → ℝ × ℝ := fun c => ((c.1.1 : ℝ) / (L : ℝ), (c.2.1 : ℝ) / (L : ℝ))
  have hwg_ae : ∀ c, ∀ᵐ y ∂(volume.restrict unitSquare), wg c y = ug (fractPt (y.1 - (τ c).1, y.2 - (τ c).2)) := fun c => by
    filter_upwards [ae_restrict_mem measurableSet_unitSquare, ae_openUnitSquare] with y hy ho
    exact chessTile_eq_fractSub k hp_g.2.2.1 hp_g.2.2.2.2.2.1 hp_g.2.2.2.2.2.2 c.1 c.2 hy ho.1 ho.2
  have hvh_ae : ∀ c, ∀ᵐ y ∂(volume.restrict unitSquare), vh c y = uh (fractPt (y.1 - (τ c).1, y.2 - (τ c).2)) := fun c => by
    filter_upwards [ae_restrict_mem measurableSet_unitSquare, ae_openUnitSquare] with y hy ho
    exact chessTile_eq_fractSub k hp_h.2.2.1 hp_h.2.2.2.2.2.1 hp_h.2.2.2.2.2.2 c.1 c.2 hy ho.1 ho.2
  have hfc_eq : ∀ (c : Fin L × Fin L) (q : ℤ × ℤ), cL * fourierCoeff2D (vh c) q = gffEig mL q * fourierCoeff2D (wg c) q := fun c q => by
    have h1 : fourierCoeff2D (vh c) q = fourierCoeff2D (fun y => uh (fractPt (y.1 - (τ c).1, y.2 - (τ c).2))) q :=
      integral_congr_ae ((hvh_ae c).mono fun y hy => by dsimp only; rw [hy])
    have h2 : fourierCoeff2D (wg c) q = fourierCoeff2D (fun y => ug (fractPt (y.1 - (τ c).1, y.2 - (τ c).2))) q :=
      integral_congr_ae ((hwg_ae c).mono fun y hy => by dsimp only; rw [hy])
    have hibp : ∀ r : ℤ × ℤ, cL * fourierCoeff2D uh r = gffEig mL r * fourierCoeff2D ug r := fun r => by
      have hu1 : fourierCoeff2D uh r = fourierCoeff2D (torusEmbed L h.toFun) r :=
        setIntegral_congr_fun measurableSet_unitSquare fun y hy => by simp [uh, unitCellEmbed, hy]
      have hu2 : fourierCoeff2D ug r = fourierCoeff2D (torusEmbed L g.toFun) r :=
        setIntegral_congr_fun measurableSet_unitSquare fun y hy => by simp [ug, unitCellEmbed, hy]
      rw [hu1, hu2]; exact fourierCoeff2D_torusEmbed_massiveLap L 1 hL4 m g hg1 r
    rw [h1, h2, fourierCoeff2D_fractSub hp_h.1 h.supNorm_nonneg (fun y _ => hp_h.2.1 y) (τ c) q,
      fourierCoeff2D_fractSub hp_g.1 g.supNorm_nonneg (fun y _ => hp_g.2.1 y) (τ c) q]
    split_ifs
    · rw [mul_sub, show cL * (Real.cos _ * fourierCoeff2D uh q) = Real.cos _ * (cL * fourierCoeff2D uh q) by ring,
        show cL * (Real.sin _ * fourierCoeff2D uh (-q)) = Real.sin _ * (cL * fourierCoeff2D uh (-q)) by ring,
        hibp q, hibp (-q), gffEig_neg]; ring
    · exact hibp q
  let ac : Fin L × Fin L → ℤ × ℤ → ℝ := fun c q => cL * fourierCoeff2D (vh c) q
  have hcov_lim : ∀ c₁ c₂ : Fin L × Fin L,
      Tendsto (fun N => gffModeCov mL N (ac c₁) (ac c₂)) atTop
        (nhds (if c₁ = c₂ then TestFnR2.l2Inner g h else 0)) := fun c₁ c₂ => by
    have hrew : ∀ N, gffModeCov mL N (ac c₁) (ac c₂) =
        cL * ∫ y in unitSquare, fourierPartialSum N (wg c₁) y * vh c₂ y := fun N => by
      unfold gffModeCov; dsimp only [ac]
      have hterm : ∀ q ∈ box2D N, (cL * fourierCoeff2D (vh c₁) q) * (cL * fourierCoeff2D (vh c₂) q) * (gffEig mL q)⁻¹ =
          cL * (fourierCoeff2D (wg c₁) q * fourierCoeff2D (vh c₂) q) := fun q _ => by
        rw [hfc_eq c₁ q, show (gffEig mL q * fourierCoeff2D (wg c₁) q) * (cL * fourierCoeff2D (vh c₂) q) * (gffEig mL q)⁻¹ =
          ((gffEig mL q)⁻¹ * gffEig mL q) * (cL * (fourierCoeff2D (wg c₁) q * fourierCoeff2D (vh c₂) q)) by ring,
          inv_mul_cancel₀ (gffEig_pos hmL q).ne', one_mul]
      rw [show (∑ q ∈ box2D N, (cL * fourierCoeff2D (vh c₁) q) * (cL * fourierCoeff2D (vh c₂) q) * (gffEig mL q)⁻¹) =
          ∑ q ∈ box2D N, cL * (fourierCoeff2D (wg c₁) q * fourierCoeff2D (vh c₂) q) from Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
      unfold fourierPartialSum; simp_rw [Finset.sum_mul]
      rw [integral_finsetSum (μ := volume.restrict unitSquare) (box2D N)
        (f := fun q y => fourierCoeff2D (wg c₁) q * fourierBasis2D q y * vh c₂ y) fun q _ =>
        (integrableOn_const (C := |fourierCoeff2D (wg c₁) q| * Real.sqrt 2 * h.supNorm) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          (((continuous_fourierBasis2D q).measurable.const_mul _).mul (hvh_m c₂)).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_fourierBasis2D_le q y) (abs_nonneg _)) (hvh_bd c₂ y hy) (abs_nonneg _) (by positivity))]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [show (fun y => fourierCoeff2D (wg c₁) q * fourierBasis2D q y * vh c₂ y) = fun y => fourierCoeff2D (wg c₁) q * (vh c₂ y * fourierBasis2D q y) from funext fun _ => by ring,
        integral_const_mul]; rfl
    have hL2w : Tendsto (fun N => ∫ y in unitSquare, (fourierPartialSum N (wg c₁) y - wg c₁ y) ^ 2) atTop (nhds 0) := by
      refine (tendsto_fourierPartialSum_L2 L 1 hL4 g hg1).congr fun N => ?_
      have h1 : ∀ y, fourierPartialSum N (wg c₁) y = fourierPartialSum N ug (fractPt (y.1 - (τ c₁).1, y.2 - (τ c₁).2)) := fun y => by
        rw [← fourierPartialSum_fractSub N hp_g.1 g.supNorm_nonneg (fun z _ => hp_g.2.1 z) (τ c₁) y]
        exact Finset.sum_congr rfl fun q _ => congrArg (· * _) (integral_congr_ae ((hwg_ae c₁).mono fun z hz => by dsimp only; rw [hz]))
      have h2 : ∫ y in unitSquare, (fourierPartialSum N (wg c₁) y - wg c₁ y) ^ 2 =
          ∫ y in unitSquare, (fourierPartialSum N ug (fractPt (y.1 + (-(τ c₁).1), y.2 + (-(τ c₁).2))) -
            ug (fractPt (y.1 + (-(τ c₁).1), y.2 + (-(τ c₁).2)))) ^ 2 :=
        integral_congr_ae ((hwg_ae c₁).mono fun y hy => by dsimp only; rw [h1 y, hy]; simp only [sub_eq_add_neg])
      have hP_m : Measurable (fourierPartialSum N ug) := Finset.measurable_sum _ fun q _ => (continuous_fourierBasis2D q).measurable.const_mul _
      have hint_sq : IntegrableOn (fun x => (fourierPartialSum N ug x - ug x) ^ 2) unitSquare volume :=
        (integrableOn_const (C := ((∑ q ∈ box2D N, |fourierCoeff2D ug q| * Real.sqrt 2) + g.supNorm) ^ 2)
          (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono' ((hP_m.sub hp_g.1).pow_const 2).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_unitSquare).mono fun x _ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun q _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_fourierBasis2D_le q x) (abs_nonneg _)))
              (hp_g.2.1 x))) 2)
      rw [h2, integral_unitSquare_fractAdd (-(τ c₁).1, -(τ c₁).2) hint_sq]
      refine setIntegral_congr_fun measurableSet_unitSquare fun x hx => ?_
      have hps : fourierPartialSum N ug x = fourierPartialSum N (torusEmbed L g.toFun) x :=
        Finset.sum_congr rfl fun q _ => congrArg (· * _) (setIntegral_congr_fun measurableSet_unitSquare fun z hz => by simp [ug, unitCellEmbed, hz])
      rw [hps]; simp [ug, unitCellEmbed, hx]
    have htarget : cL * ∫ y in unitSquare, wg c₁ y * vh c₂ y = if c₁ = c₂ then TestFnR2.l2Inner g h else 0 := by
      split_ifs with heq
      · subst heq
        have hint_gh : IntegrableOn (fun x => ug x * uh x) unitSquare volume :=
          (integrableOn_const (C := g.supNorm * h.supNorm) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
            (hp_g.1.mul hp_h.1).aestronglyMeasurable (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hp_g.2.1 x) (hp_h.2.1 x) (abs_nonneg _) g.supNorm_nonneg)
        have h1 : ∫ y in unitSquare, wg c₁ y * vh c₁ y = ∫ x in unitSquare, torusEmbed L g.toFun x * torusEmbed L h.toFun x := by
          have h1a : ∫ y in unitSquare, wg c₁ y * vh c₁ y =
              ∫ y in unitSquare, ug (fractPt (y.1 + (-(τ c₁).1), y.2 + (-(τ c₁).2))) * uh (fractPt (y.1 + (-(τ c₁).1), y.2 + (-(τ c₁).2))) :=
            integral_congr_ae (by filter_upwards [hwg_ae c₁, hvh_ae c₁] with y ha hb; rw [ha, hb]; simp only [sub_eq_add_neg])
          rw [h1a, integral_unitSquare_fractAdd (-(τ c₁).1, -(τ c₁).2) hint_gh]
          exact setIntegral_congr_fun measurableSet_unitSquare fun x hx => by simp [ug, uh, unitCellEmbed, hx]
        rw [h1]; exact integral_torusEmbed_mul_eq_l2Inner L 1 hL4 g h hg1 (TestFnR2.massiveLap_supportedIn m hg1)
      · have h0 : ∀ y ∈ unitSquare, wg c₁ y * vh c₂ y = 0 := fun y _ => by
          by_cases h1 : y ∈ innerCell L c₁
          · have h2 : y ∉ innerCell L c₂ := fun hm => heq (by
              have hLp : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
              simp only [innerCell, Set.mem_prod, Set.mem_Icc] at h1 hm
              have h1x : (c₁.1.1 : ℝ) + 1 / 4 ≤ (c₂.1.1 : ℝ) + 3 / 4 := (div_le_div_iff_of_pos_right hLp).mp (h1.1.1.trans hm.1.2)
              have h2x : (c₂.1.1 : ℝ) + 1 / 4 ≤ (c₁.1.1 : ℝ) + 3 / 4 := (div_le_div_iff_of_pos_right hLp).mp (hm.1.1.trans h1.1.2)
              have h1y : (c₁.2.1 : ℝ) + 1 / 4 ≤ (c₂.2.1 : ℝ) + 3 / 4 := (div_le_div_iff_of_pos_right hLp).mp (h1.2.1.trans hm.2.2)
              have h2y : (c₂.2.1 : ℝ) + 1 / 4 ≤ (c₁.2.1 : ℝ) + 3 / 4 := (div_le_div_iff_of_pos_right hLp).mp (hm.2.1.trans h1.2.2)
              have hx : c₁.1.1 = c₂.1.1 := by
                have hlt : |(c₁.1.1 : ℤ) - (c₂.1.1 : ℤ)| < 1 := by exact_mod_cast (abs_lt.mpr ⟨by linarith, by linarith⟩ : |(c₁.1.1 : ℝ) - (c₂.1.1 : ℝ)| < 1)
                rcases abs_lt.mp hlt with ⟨_, _⟩; omega
              have hy' : c₁.2.1 = c₂.2.1 := by
                have hlt : |(c₁.2.1 : ℤ) - (c₂.2.1 : ℤ)| < 1 := by exact_mod_cast (abs_lt.mpr ⟨by linarith, by linarith⟩ : |(c₁.2.1 : ℝ) - (c₂.2.1 : ℝ)| < 1)
                rcases abs_lt.mp hlt with ⟨_, _⟩; omega
              exact Prod.ext (Fin.ext hx) (Fin.ext hy'))
            have hv0 : vh c₂ y = 0 := by
              unfold vh; rw [chessTile_eq_translate_of_symm k hp_h.2.2.2.2.2.1 hp_h.2.2.2.2.2.2 c₂.1 c₂.2 y]
              split_ifs with hc
              · exact hp_h.2.2.1 _ fun hm => h2 (by
                  simp only [innerCell, Nat.cast_zero, zero_add, Set.mem_prod, Set.mem_Icc] at hm ⊢
                  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [add_div] <;> linarith [hm.1.1, hm.1.2, hm.2.1, hm.2.2])
              · rfl
            rw [hv0, mul_zero]
          · have hw0 : wg c₁ y = 0 := by
              unfold wg; rw [chessTile_eq_translate_of_symm k hp_g.2.2.2.2.2.1 hp_g.2.2.2.2.2.2 c₁.1 c₁.2 y]
              split_ifs with hc
              · exact hp_g.2.2.1 _ fun hm => h1 (by
                  simp only [innerCell, Nat.cast_zero, zero_add, Set.mem_prod, Set.mem_Icc] at hm ⊢
                  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [add_div] <;> linarith [hm.1.1, hm.1.2, hm.2.1, hm.2.2])
              · rfl
            rw [hw0, zero_mul]
        rw [setIntegral_eq_zero_of_forall_eq_zero h0, mul_zero]
    rw [← htarget]; simp_rw [hrew]; refine Tendsto.const_mul cL ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiff : ∀ N, |(∫ y in unitSquare, fourierPartialSum N (wg c₁) y * vh c₂ y) - ∫ y in unitSquare, wg c₁ y * vh c₂ y| ≤
        h.supNorm * Real.sqrt (∫ y in unitSquare, (fourierPartialSum N (wg c₁) y - wg c₁ y) ^ 2) := fun N => by
      have hP_m : Measurable (fourierPartialSum N (wg c₁)) := Finset.measurable_sum _ fun q _ => (continuous_fourierBasis2D q).measurable.const_mul _
      have hi1 : IntegrableOn (fun y => fourierPartialSum N (wg c₁) y * vh c₂ y) unitSquare volume :=
        ((integrableOn_const (C := (∑ q ∈ box2D N, |fourierCoeff2D (wg c₁) q| * Real.sqrt 2) * h.supNorm)
          (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono' (hP_m.mul (hvh_m c₂)).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
            rw [Real.norm_eq_abs, abs_mul]
            refine mul_le_mul ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_fourierBasis2D_le q y) (abs_nonneg _)))
              (hvh_bd c₂ y hy) (abs_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)))
      have hi2 : IntegrableOn (fun y => wg c₁ y * vh c₂ y) unitSquare volume :=
        (integrableOn_const (C := g.supNorm * h.supNorm) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          ((hwg_m c₁).mul (hvh_m c₂)).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (abs_chessTile_le k g.supNorm_nonneg (fun z _ => hp_g.2.1 z) c₁.1 c₁.2 y) (hvh_bd c₂ y hy) (abs_nonneg _) g.supNorm_nonneg)
      have hsq1 : IntegrableOn (fun y => (fourierPartialSum N (wg c₁) y - wg c₁ y) ^ 2) unitSquare volume :=
        (integrableOn_const (C := ((∑ q ∈ box2D N, |fourierCoeff2D (wg c₁) q| * Real.sqrt 2) + g.supNorm) ^ 2)
          (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono' ((hP_m.sub (hwg_m c₁)).pow_const 2).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_unitSquare).mono fun y _ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun q _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_fourierBasis2D_le q y) (abs_nonneg _)))
              (abs_chessTile_le k g.supNorm_nonneg (fun z _ => hp_g.2.1 z) c₁.1 c₁.2 y))) 2)
      have hsq2 : IntegrableOn (fun y => (vh c₂ y) ^ 2) unitSquare volume :=
        (integrableOn_const (C := h.supNorm ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          ((hvh_m c₂).pow_const 2).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hvh_bd c₂ y hy) 2)
      have hcs := integral_mul_cauchy_schwarz (μ := volume.restrict unitSquare) (hP_m.sub (hwg_m c₁)) (hvh_m c₂) hsq1 hsq2
      have hvh_l2 : ∫ y in unitSquare, (vh c₂ y) ^ 2 ≤ h.supNorm ^ 2 := by
        calc ∫ y in unitSquare, (vh c₂ y) ^ 2 ≤ ∫ _y in unitSquare, h.supNorm ^ 2 :=
              integral_mono_ae hsq2 (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
                ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by dsimp only; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hvh_bd c₂ y hy) 2)
          _ = h.supNorm ^ 2 := by rw [setIntegral_const, Measure.real_def, volume_unitSquare, ENNReal.toReal_one, smul_eq_mul, one_mul]
      rw [← integral_sub hi1 hi2, show (fun y => fourierPartialSum N (wg c₁) y * vh c₂ y - wg c₁ y * vh c₂ y) =
          fun y => (fourierPartialSum N (wg c₁) y - wg c₁ y) * vh c₂ y from funext fun _ => by ring]
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq h.supNorm_nonneg, ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt (hcs.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hvh_l2 (integral_nonneg fun _ => sq_nonneg _)))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => by simpa [Real.norm_eq_abs] using hdiff N) ?_
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using ((Real.continuous_sqrt.tendsto 0).comp hL2w).const_mul h.supNorm
  have hN_ex : ∀ r : ℕ, ∃ N : ℕ,
      (∀ c : Fin L × Fin L, ∫ ω, (cL * wickSmeared mL N 1 (vh c) ω - cL * W c.1 c.2 ω) ^ 2 ∂μ ≤ (1 / 2 : ℝ) ^ r) ∧
      (∀ c₁ c₂ : Fin L × Fin L, |gffModeCov mL N (ac c₁) (ac c₂) - (if c₁ = c₂ then TestFnR2.l2Inner g h else 0)| ≤
        (1 : ℝ) / (((8 * L ^ 2 : ℕ) + 1 : ℝ) * ((r : ℝ) + 1))) := fun r => by
    have hL2_ev : ∀ c : Fin L × Fin L, ∀ᶠ N in atTop, ∫ ω, (cL * wickSmeared mL N 1 (vh c) ω - cL * W c.1 c.2 ω) ^ 2 ∂μ ≤ (1 / 2 : ℝ) ^ r := fun c => by
      have hconv : Tendsto (fun N : ℕ => ∫ ω, (cL * wickSmeared mL N 1 (vh c) ω - cL * W c.1 c.2 ω) ^ 2 ∂μ) atTop (nhds 0) := by
        have h1 : Tendsto (fun N : ℕ => cL ^ 2 * (wickConvConst mL 1 * (∫ x in unitSquare, (vh c x) ^ 2) * ((N : ℝ) + 1)⁻¹)) atTop (nhds 0) := by
          have hinv : Tendsto (fun N : ℕ => cL ^ 2 * (wickConvConst mL 1 * ∫ x in unitSquare, (vh c x) ^ 2) * ((N : ℝ) + 1)⁻¹) atTop (nhds 0) := by
            simpa only [mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).const_mul
              (cL ^ 2 * (wickConvConst mL 1 * ∫ x in unitSquare, (vh c x) ^ 2))
          exact hinv.congr fun _ => by ring
        refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun N => ?_) h1
        rw [show ∫ ω, (cL * wickSmeared mL N 1 (vh c) ω - cL * W c.1 c.2 ω) ^ 2 ∂μ =
            cL ^ 2 * ‖wickSmearedLp mL hmL N 1 (hvh_m c) h.supNorm_nonneg (hvh_bd c) -
              wickSmearedLimit mL hmL le_rfl (hvh_m c) h.supNorm_nonneg (hvh_bd c)‖ ^ 2 from by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]; refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (wickSmearedLp mL hmL N 1 (hvh_m c) h.supNorm_nonneg (hvh_bd c))
              (wickSmearedLimit mL hmL le_rfl (hvh_m c) h.supNorm_nonneg (hvh_bd c)),
            MemLp.coeFn_toLp (memLp_wickSmeared mL hmL N 1 (hvh_m c) h.supNorm_nonneg (hvh_bd c) 2 (by simp)), hW_ae c.1 c.2] with ω hsub hlp hwae
          rw [hsub, Pi.sub_apply]; dsimp only [wickSmearedLp]; rw [hlp, ← hwae, RCLike.inner_apply, conj_trivial]; ring]
        exact mul_le_mul_of_nonneg_left (norm_sq_wickSmearedLp_sub_limit_le mL hmL N le_rfl (hvh_m c) h.supNorm_nonneg (hvh_bd c)) (sq_nonneg _)
      exact (hconv.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ r))).mono fun _ h => h.le
    have hcov_ev : ∀ p : (Fin L × Fin L) × (Fin L × Fin L), ∀ᶠ N in atTop,
        |gffModeCov mL N (ac p.1) (ac p.2) - (if p.1 = p.2 then TestFnR2.l2Inner g h else 0)| ≤
          (1 : ℝ) / (((8 * L ^ 2 : ℕ) + 1 : ℝ) * ((r : ℝ) + 1)) := fun ⟨c₁, c₂⟩ =>
      eventually_atTop.mpr ((Metric.tendsto_atTop.mp (hcov_lim c₁ c₂)
        ((1 : ℝ) / (((8 * L ^ 2 : ℕ) + 1 : ℝ) * ((r : ℝ) + 1))) (by positivity)).imp fun _ hN n hn => by
        have hlt := hN n hn; rw [Real.dist_eq] at hlt; exact hlt.le)
    obtain ⟨N, hN1, hN2⟩ := ((eventually_all.mpr hL2_ev).and (eventually_all.mpr hcov_ev)).exists
    exact ⟨N, hN1, fun c₁ c₂ => hN2 (c₁, c₂)⟩
  choose Nseq hL2seq hcovseq using hN_ex
  let eIdx : Fin (8 * L ^ 2) ≃ (Fin L × Fin L) × Fin 8 := (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, sq]; ring)).symm
  let Xseq : ℕ → Fin L × Fin L → GFFSample → ℝ := fun r c ω => cL * wickSmeared mL (Nseq r) 1 (vh c) ω
  let S₀ : ℝ := 8 * TestFnR2.l2Inner g h
  let Bseq : ℕ → ℝ := fun r => ((S₀ + ((r : ℝ) + 1)⁻¹) ^ 4) ^ (L ^ 2)
  have hB_lim : Tendsto Bseq atTop (nhds ((S₀ ^ 4) ^ (L ^ 2))) := by
    have hinv : Tendsto (fun r : ℕ => ((r : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [Bseq, add_zero] using ((tendsto_const_nhds.add hinv).pow 4).pow (L ^ 2)
  have hS₀_nn : 0 ≤ S₀ := mul_nonneg (by norm_num) (l2Inner_massiveLap_nonneg hm g)
  have hprod_le : ∀ r : ℕ, ∫ ω, ∏ c : Fin L × Fin L, (Xseq r c ω) ^ 8 ∂μ ≤ Bseq r := fun r => by
    set η : ℝ := (1 : ℝ) / (((8 * L ^ 2 : ℕ) + 1 : ℝ) * ((r : ℝ) + 1))
    let av : Fin (8 * L ^ 2) → Unit → ℤ × ℤ → ℝ := fun v _ q => ac (eIdx v).1 q
    have hrow : ∀ u_v : Fin (8 * L ^ 2),
        ∑ v ∈ Finset.univ.erase u_v,
          (∫ q : Unit × Unit, |gffModeCov mL (Nseq r) (av u_v q.1) (av v q.2)| ^ 1 ∂((Measure.dirac ()).prod (Measure.dirac ()))) ^ ((1 : ℝ) / (1 : ℕ)) ≤
          S₀ + ((r : ℝ) + 1)⁻¹ := fun u_v => by
      simp only [Nat.cast_one, div_one, Real.rpow_one, pow_one, Measure.dirac_prod_dirac, integral_dirac]
      let c₀ := (eIdx u_v).1
      calc ∑ v ∈ Finset.univ.erase u_v, |gffModeCov mL (Nseq r) (ac c₀) (ac (eIdx v).1)|
          ≤ ∑ v : Fin (8 * L ^ 2), |gffModeCov mL (Nseq r) (ac c₀) (ac (eIdx v).1)| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => abs_nonneg _
        _ = ∑ c : Fin L × Fin L, ∑ _t : Fin 8, |gffModeCov mL (Nseq r) (ac c₀) (ac c)| := by
            rw [← eIdx.symm.sum_comp, Fintype.sum_prod_type]; simp only [eIdx.apply_symm_apply]
        _ ≤ ∑ c : Fin L × Fin L, ∑ _t : Fin 8, ((if c₀ = c then TestFnR2.l2Inner g h else 0) + η) :=
            Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun _ _ => by
              have h1 := hcovseq r c₀ c; have h2 : 0 ≤ (if c₀ = c then TestFnR2.l2Inner g h else 0) := by split_ifs; exact l2Inner_massiveLap_nonneg hm g; exact le_rfl
              have h3 := abs_add_le (gffModeCov mL (Nseq r) (ac c₀) (ac c) - if c₀ = c then TestFnR2.l2Inner g h else 0) (if c₀ = c then TestFnR2.l2Inner g h else 0)
              rw [sub_add_cancel, abs_of_nonneg h2] at h3; linarith
        _ = S₀ + ((8 * L ^ 2 : ℕ) : ℝ) * η := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, Finset.sum_add_distrib]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀), if_pos rfl,
              Finset.sum_eq_zero (fun c hc => by rw [if_neg (Finset.ne_of_mem_erase hc).symm, mul_zero]), add_zero]
            simp only [Fintype.card_prod, Fintype.card_fin, ← sq]; dsimp [S₀]; push_cast; ring
        _ ≤ S₀ + ((r : ℝ) + 1)⁻¹ := by
            have hη : ((8 * L ^ 2 : ℕ) : ℝ) * η ≤ ((r : ℝ) + 1)⁻¹ := by
              dsimp only [η]; rw [one_div, mul_inv, ← mul_assoc]
              exact (mul_le_mul_of_nonneg_right ((mul_inv_le_iff₀ (by positivity)).mpr (by linarith)) (by positivity)).trans_eq (one_mul _)
            linarith
    have hwick := abs_integral_prod_smeared_wickPoly_le_rowSum_pow mL hmL (Nseq r) (8 * L ^ 2) 1 (4 * L ^ 2)
      le_rfl (by ring) (fun _ => Measure.dirac ()) av (fun _ _ _ => measurable_const)
      ⟨cL * h.supNorm * Real.sqrt 2, by have := h.supNorm_nonneg; positivity, fun v _ q _ => by
        dsimp only [av, ac, fourierCoeff2D]; rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_assoc]
        refine mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs).trans ?_) (sq_nonneg _)
        calc ∫ y in unitSquare, |vh (eIdx v).1 y * fourierBasis2D q y| ≤ ∫ _y in unitSquare, h.supNorm * Real.sqrt 2 :=
              integral_mono_ae ((integrableOn_const (C := h.supNorm * Real.sqrt 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
                (((hvh_m _).mul (continuous_fourierBasis2D q).measurable).abs.aestronglyMeasurable)
                ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
                  rw [Real.norm_eq_abs, abs_abs, abs_mul]; exact mul_le_mul (hvh_bd _ y hy) (abs_fourierBasis2D_le q y) (abs_nonneg _) h.supNorm_nonneg))
                (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
                ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by dsimp only; rw [abs_mul]; exact mul_le_mul (hvh_bd _ y hy) (abs_fourierBasis2D_le q y) (abs_nonneg _) h.supNorm_nonneg)
          _ = h.supNorm * Real.sqrt 2 := by rw [setIntegral_const, Measure.real_def, volume_unitSquare, ENNReal.toReal_one, smul_eq_mul, one_mul]⟩
      (by positivity) hrow
    have hprod_eq : ∀ ω, (∏ v : Fin (8 * L ^ 2), ∫ x : Unit,
        wickPoly 1 (gffModeVarBox mL (Nseq r) (av v x)) (linMode (box2D (Nseq r)) (av v x) ω) ∂Measure.dirac ()) =
        ∏ c : Fin L × Fin L, (Xseq r c ω) ^ 8 := fun ω => by
      simp_rw [integral_dirac, wickPoly_one]
      have hlin : ∀ v : Fin (8 * L ^ 2), linMode (box2D (Nseq r)) (av v ()) ω = Xseq r (eIdx v).1 ω := fun v => by
        dsimp only [linMode, av, ac, Xseq]
        rw [wickSmeared_one_eq_sum mL (Nseq r) (hvh_m _) h.supNorm_nonneg (hvh_bd _), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hlin]; rw [← eIdx.symm.prod_comp (fun v => Xseq r (eIdx v).1 ω)]
      simp_rw [eIdx.apply_symm_apply, Fintype.prod_prod_type, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ((le_abs_self _).trans (show |∫ ω, ∏ c : Fin L × Fin L, (Xseq r c ω) ^ 8 ∂μ| ≤ _ from by
      dsimp only [μ, torusGFFMeasure]; simpa only [hprod_eq, Nat.cast_one, one_mul] using hwick)).trans_eq (by dsimp [Bseq]; rw [pow_mul])
  have hprod_int : ∀ r, Integrable (fun ω => ∏ c : Fin L × Fin L, (Xseq r c ω) ^ 8) μ := fun r =>
    memLp_one_iff_integrable.mp (memLp_finset_prod_of_all Finset.univ (fun c _ q hq =>
      memLp_pow_of_memLp_all (fun s hs => (memLp_wickSmeared mL hmL (Nseq r) 1 (hvh_m c) h.supNorm_nonneg (hvh_bd c) s hs).const_mul cL) 8 q hq) 1 (by simp))
  have hL2_int : ∀ r c, Integrable (fun ω => (Xseq r c ω - cL * W c.1 c.2 ω) ^ 2) μ := fun r c =>
    (((memLp_wickSmeared mL hmL (Nseq r) 1 (hvh_m c) h.supNorm_nonneg (hvh_bd c) 2 (by simp)).const_mul cL).sub
      (((Lp.memLp (wickSmearedLimit mL hmL le_rfl (hvh_m c) h.supNorm_nonneg (hvh_bd c))).ae_eq (hW_ae c.1 c.2).symm).const_mul cL)).integrable_sq
  simpa only [Fintype.prod_prod_type] using
    lintegral_prod_le_of_L2_summable 4 Xseq (fun c ω => cL * W c.1 c.2 ω)
      (fun r c => (measurable_wickSmeared_box2D mL (Nseq r) 1 (hvh_m c) h.supNorm_nonneg (hvh_bd c)).const_mul cL)
      (fun c => (hW_meas c.1 c.2).const_mul cL) hL2seq hL2_int hB_lim hprod_int hprod_le

end

end SymmetryPhysics.QFT2D.Phi42D
