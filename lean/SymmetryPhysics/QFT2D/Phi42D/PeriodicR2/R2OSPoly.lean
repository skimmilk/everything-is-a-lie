/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.InfiniteVolumeR2
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.MathlibOSInnerProduct

/-!
# Positive-Time Polynomial Algebra and Infinite-Volume `ℝ²` OS Bilinear Pairing

Defines the positive-time test-function class `PosTestFnR2` (`x₁ ≤ 0 → f(x) = 0`), the polynomial
algebra `PosPolyR2 := (List PosTestFnR2) →₀ ℝ`, spatial and positive-time shift maps
(`posPolySpaceShift`, `posPolyTimeShift`), list-indexed Schwinger functions
(`torusListSchwinger`, `phi4R2ListSchwinger`), and the infinite-volume `ℝ²` OS bilinear pairing
`phi4R2OSBilinFun`, together with its bilinearity, symmetry, and vacuum normalization.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Positive-Time Test Functions and Polynomial Algebra -/

/-- Smooth compactly supported test function on `ℝ²` vanishing on `{x | x.1 ≤ 0}`. -/
@[ext]
structure PosTestFnR2 where
  fn : TestFnR2
  posSupp : ∀ x : ℝ × ℝ, x.1 ≤ 0 → fn.toFun x = 0

namespace PosTestFnR2

/-- Spatial translation `x ↦ f(x₁, x₂ - a)` on `PosTestFnR2`. -/
def translateSpace (a : ℝ) (f : PosTestFnR2) : PosTestFnR2 where
  fn := f.fn.translate (0, a)
  posSupp := fun x hx => f.posSupp (x.1 - 0, x.2 - a) (by simpa using hx)

/-- Positive-time shift `x ↦ f(x₁ - t, x₂)` (`t ≥ 0`) on `PosTestFnR2`. -/
def translateTime (t : ℝ) (ht : 0 ≤ t) (f : PosTestFnR2) : PosTestFnR2 where
  fn := f.fn.translate (t, 0)
  posSupp := fun x hx => f.posSupp (x.1 - t, x.2 - 0) (by dsimp; linarith)

@[simp] theorem translateSpace_zero (f : PosTestFnR2) : f.translateSpace 0 = f := by
  ext x; simp [translateSpace]

theorem translateSpace_add (a b : ℝ) (f : PosTestFnR2) :
    (f.translateSpace b).translateSpace a = f.translateSpace (a + b) := by
  ext x; simp [translateSpace, TestFnR2.translate_translate]

@[simp] theorem translateTime_zero (f : PosTestFnR2) : f.translateTime 0 le_rfl = f := by
  ext x; simp [translateTime]

theorem translateTime_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : PosTestFnR2) :
    (f.translateTime t ht).translateTime s hs = f.translateTime (s + t) (add_nonneg hs ht) := by
  ext x; simp [translateTime, TestFnR2.translate_translate]

theorem translateTime_translateSpace (a : ℝ) {t : ℝ} (ht : 0 ≤ t) (f : PosTestFnR2) :
    (f.translateSpace a).translateTime t ht = (f.translateTime t ht).translateSpace a := by
  ext x; simp [translateSpace, translateTime, TestFnR2.translate_translate]

/-- Embeds `f : PosTestFnR2` as a unit-torus `PosTimeTest` on `T²_{2^k}` with exact field match
`phiSmearedPos (torusMass (2^k) m) hLm (f.toPosTimeTest k) = phiTorusFn k hm f.fn`. -/
def toPosTimeTest (k : ℕ) (f : PosTestFnR2) : PosTimeTest where
  toFun := fun y => ((2 ^ k : ℕ) : ℝ) ^ 2 * torusEmbed (2 ^ k) f.fn.toFun y
  measurable := (measurable_torusEmbed (2 ^ k) f.fn.measurable).const_mul _
  bound := ((2 ^ k : ℕ) : ℝ) ^ 2 * f.fn.supNorm
  bound_nonneg := mul_nonneg (sq_nonneg _) f.fn.supNorm_nonneg
  abs_le := fun y _ => by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ f.fn.abs_le_supNorm y) (sq_nonneg _)
  support_pos := fun y hy hhalf => by
    have hneg : ((2 ^ k : ℕ) : ℝ) * (y.1 - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith [hy.1.2])
    simp only [torusEmbed, if_neg (not_le.mpr hhalf)]
    rw [f.posSupp _ hneg, mul_zero]

theorem phiSmearedPos_toPosTimeTest (k : ℕ) {m : ℝ} (hm : 0 < m) (f : PosTestFnR2) :
    phiSmearedPos (torusMass (2 ^ k) m) (by unfold torusMass; positivity) (f.toPosTimeTest k) =
      phiTorusFn k hm f.fn := rfl

end PosTestFnR2

/-- Finite real linear combinations of positive-time field monomials `∏_{f ∈ l} φ(f)`. -/
abbrev PosPolyR2 := (List PosTestFnR2) →₀ ℝ

/-- Unit (vacuum) polynomial `1 = single [] 1`. -/
def posPolyOne : PosPolyR2 := Finsupp.single [] 1

/-- Spatial translation linear map on `PosPolyR2`. -/
def posPolySpaceShift (a : ℝ) : PosPolyR2 →ₗ[ℝ] PosPolyR2 :=
  Finsupp.lmapDomain ℝ ℝ (List.map (PosTestFnR2.translateSpace a))

/-- Positive-time shift linear map on `PosPolyR2` for `t ≥ 0`. -/
def posPolyTimeShift (t : ℝ) (ht : 0 ≤ t) : PosPolyR2 →ₗ[ℝ] PosPolyR2 :=
  Finsupp.lmapDomain ℝ ℝ (List.map (PosTestFnR2.translateTime t ht))

theorem posPolySpaceShift_zero : posPolySpaceShift 0 = LinearMap.id := by
  refine LinearMap.ext fun P => Finsupp.induction_linear P (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun l c => ?_
  simp only [posPolySpaceShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, LinearMap.id_apply]
  congr 1; exact (List.map_congr_left fun f _ => PosTestFnR2.translateSpace_zero f).trans (List.map_id l)

theorem posPolySpaceShift_add (a b : ℝ) :
    posPolySpaceShift (a + b) = (posPolySpaceShift a).comp (posPolySpaceShift b) := by
  refine LinearMap.ext fun P => Finsupp.induction_linear P (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun l c => ?_
  simp only [LinearMap.comp_apply, posPolySpaceShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    List.map_map]
  congr 1; exact List.map_congr_left fun f _ => (PosTestFnR2.translateSpace_add a b f).symm

theorem posPolySpaceShift_one (a : ℝ) : posPolySpaceShift a posPolyOne = posPolyOne := by
  simp [posPolySpaceShift, posPolyOne]

theorem posPolyTimeShift_zero : posPolyTimeShift 0 le_rfl = LinearMap.id := by
  refine LinearMap.ext fun P => Finsupp.induction_linear P (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun l c => ?_
  simp only [posPolyTimeShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, LinearMap.id_apply]
  congr 1; exact (List.map_congr_left fun f _ => PosTestFnR2.translateTime_zero f).trans (List.map_id l)

theorem posPolyTimeShift_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    posPolyTimeShift (s + t) (add_nonneg hs ht) =
      (posPolyTimeShift s hs).comp (posPolyTimeShift t ht) := by
  refine LinearMap.ext fun P => Finsupp.induction_linear P (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun l c => ?_
  simp only [LinearMap.comp_apply, posPolyTimeShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    List.map_map]
  congr 1; exact List.map_congr_left fun f _ => (PosTestFnR2.translateTime_add hs ht f).symm

theorem posPolyTimeShift_one {t : ℝ} (ht : 0 ≤ t) : posPolyTimeShift t ht posPolyOne = posPolyOne := by
  simp [posPolyTimeShift, posPolyOne]

theorem posPolyTimeShift_comm_spaceShift (a : ℝ) {t : ℝ} (ht : 0 ≤ t) (P : PosPolyR2) :
    posPolyTimeShift t ht (posPolySpaceShift a P) = posPolySpaceShift a (posPolyTimeShift t ht P) := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | single l c =>
    simp only [posPolyTimeShift, posPolySpaceShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      List.map_map]
    congr 1; exact List.map_congr_left fun f _ => PosTestFnR2.translateTime_translateSpace a ht f

/-! ### 2. List-Indexed Schwinger Functions and OS Bilinear Pairing -/

/-- List-indexed torus Schwinger function `S^{(L.length)}_{T²_{2^k}}(L)`. -/
def torusListSchwinger (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (L : List TestFnR2) : ℝ :=
  torusSchwinger k hm hlam L.length (fun i => L.get i)

/-- List-indexed infinite-volume `ℝ²` Schwinger function `S^{(L.length)}_{ℝ²}(L)`. -/
def phi4R2ListSchwinger (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (L : List TestFnR2) : ℝ :=
  phi4R2Schwinger m hm lam hlam L.length (fun i => L.get i)

theorem tendsto_torusListSchwinger_subseq (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (L : List TestFnR2) :
    Tendsto (fun j => torusListSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam L) atTop
      (nhds (phi4R2ListSchwinger m hm lam hlam L)) :=
  tendsto_torusSchwinger_subseq m hm lam hlam L.length (fun i => L.get i)

theorem phi4R2ListSchwinger_nil (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    phi4R2ListSchwinger m hm lam hlam [] = 1 :=
  phi4R2Schwinger_zero m hm lam hlam _

private lemma phi4R2Schwinger_cast {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (f₁ : Fin n₁ → TestFnR2) (f₂ : Fin n₂ → TestFnR2)
    (hf : ∀ i : Fin n₁, f₁ i = f₂ (finCongr h i)) :
    phi4R2Schwinger m hm lam hlam n₁ f₁ = phi4R2Schwinger m hm lam hlam n₂ f₂ := by
  subst h; congr 1; funext i; exact hf i

theorem phi4R2ListSchwinger_map_reflect1 (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (L : List TestFnR2) :
    phi4R2ListSchwinger m hm lam hlam (L.map TestFnR2.reflect1) = phi4R2ListSchwinger m hm lam hlam L := by
  unfold phi4R2ListSchwinger
  rw [phi4R2Schwinger_cast (List.length_map _) m hm lam hlam _ (fun i => (L.get i).reflect1) (fun i => by simp)]
  exact phi4R2Schwinger_reflect1 m hm lam hlam (fun i => L.get i)

theorem phi4R2ListSchwinger_map_translate (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (a : ℝ × ℝ) (L : List TestFnR2) :
    phi4R2ListSchwinger m hm lam hlam (L.map (TestFnR2.translate a)) = phi4R2ListSchwinger m hm lam hlam L := by
  unfold phi4R2ListSchwinger
  rw [phi4R2Schwinger_cast (List.length_map _) m hm lam hlam _ (fun i => (L.get i).translate a) (fun i => by simp)]
  exact phi4R2Schwinger_translate m hm lam hlam a (fun i => L.get i)

theorem phi4R2ListSchwinger_append_comm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (L₁ L₂ : List TestFnR2) :
    phi4R2ListSchwinger m hm lam hlam (L₁ ++ L₂) = phi4R2ListSchwinger m hm lam hlam (L₂ ++ L₁) := by
  unfold phi4R2ListSchwinger
  have hlen : (L₁ ++ L₂).length = (L₂ ++ L₁).length := by simp [add_comm]
  let e1 : Fin (L₁ ++ L₂).length ≃ Fin L₁.length ⊕ Fin L₂.length :=
    (finCongr (List.length_append)).trans finSumFinEquiv.symm
  let e2 : Fin (L₂ ++ L₁).length ≃ Fin L₂.length ⊕ Fin L₁.length :=
    (finCongr (List.length_append)).trans finSumFinEquiv.symm
  let σ : Equiv.Perm (Fin (L₂ ++ L₁).length) :=
    ((finCongr hlen).symm.trans ((e1.trans (Equiv.sumComm _ _)).trans e2.symm))
  have hget : ∀ i : Fin (L₁ ++ L₂).length, (L₁ ++ L₂).get i = (L₂ ++ L₁).get (σ (finCongr hlen i)) := fun i => by
    have hσ : σ (finCongr hlen i) = e2.symm (Equiv.sumComm _ _ (e1 i)) := by simp [σ]
    rw [hσ]
    rcases hi : e1 i with a | b
    · have hi' : i = e1.symm (Sum.inl a) := by rw [← hi, Equiv.symm_apply_apply]
      rw [hi']; simp [e1, e2, List.get_eq_getElem, List.getElem_append_left a.isLt, List.getElem_append_right]
    · have hi' : i = e1.symm (Sum.inr b) := by rw [← hi, Equiv.symm_apply_apply]
      rw [hi']; simp [e1, e2, List.get_eq_getElem, List.getElem_append_left b.isLt, List.getElem_append_right]
  rw [phi4R2Schwinger_cast hlen m hm lam hlam _ (fun j => (L₂ ++ L₁).get (σ j)) hget]
  exact phi4R2Schwinger_perm m hm lam hlam σ (fun j => (L₂ ++ L₁).get j)

/-- Infinite-volume `ℝ²` Osterwalder–Schrader reflection bilinear pairing on `PosPolyR2`. -/
def phi4R2OSBilinFun (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P Q : PosPolyR2) : ℝ :=
  P.sum fun l₁ c₁ => Q.sum fun l₂ c₂ =>
    c₁ * c₂ * phi4R2ListSchwinger m hm lam hlam ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn)

theorem phi4R2OSBilinFun_add_left (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P₁ P₂ Q : PosPolyR2) :
    phi4R2OSBilinFun m hm lam hlam (P₁ + P₂) Q =
      phi4R2OSBilinFun m hm lam hlam P₁ Q + phi4R2OSBilinFun m hm lam hlam P₂ Q := by
  unfold phi4R2OSBilinFun
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun l a b => ?_)
  rw [← Finsupp.sum_add]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem phi4R2OSBilinFun_smul_left (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (r : ℝ) (P Q : PosPolyR2) :
    phi4R2OSBilinFun m hm lam hlam (r • P) Q = r * phi4R2OSBilinFun m hm lam hlam P Q := by
  unfold phi4R2OSBilinFun
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  dsimp only; rw [Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun l₂ _ => by dsimp only; simp only [smul_eq_mul]; ring

theorem phi4R2OSBilinFun_symm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P Q : PosPolyR2) :
    phi4R2OSBilinFun m hm lam hlam P Q = phi4R2OSBilinFun m hm lam hlam Q P := by
  unfold phi4R2OSBilinFun Finsupp.sum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l₂ _ => Finset.sum_congr rfl fun l₁ _ => ?_
  dsimp only
  have hS : phi4R2ListSchwinger m hm lam hlam ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) =
      phi4R2ListSchwinger m hm lam hlam ((l₂.map fun f => f.fn.reflect1) ++ l₁.map PosTestFnR2.fn) := by
    rw [← phi4R2ListSchwinger_map_reflect1 m hm lam hlam ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn),
      List.map_append, List.map_map, List.map_map]
    have h1 : (l₁.map (TestFnR2.reflect1 ∘ fun f : PosTestFnR2 => f.fn.reflect1)) = l₁.map PosTestFnR2.fn :=
      List.map_congr_left fun f _ => TestFnR2.reflect1_reflect1 f.fn
    have h2 : (l₂.map (TestFnR2.reflect1 ∘ PosTestFnR2.fn)) = l₂.map fun f => f.fn.reflect1 := rfl
    rw [h1, h2, phi4R2ListSchwinger_append_comm]
  rw [hS]; ring

theorem phi4R2OSBilinFun_one (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    phi4R2OSBilinFun m hm lam hlam posPolyOne posPolyOne = 1 := by
  simp [phi4R2OSBilinFun, posPolyOne, phi4R2ListSchwinger_nil]

end

end SymmetryPhysics.QFT2D.Phi42D
