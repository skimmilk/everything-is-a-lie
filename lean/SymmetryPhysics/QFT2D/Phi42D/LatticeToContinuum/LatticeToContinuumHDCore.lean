/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeTorusNelson
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeDirichletGreenConv

/-!
# Quarter-Torus Lattice Site Bijection and Exact Dirichlet Green Matrix Identification

Establishes the exact correspondence between the discrete torus Dirichlet covariance matrix
`latDirCovMat` (`LatticeTorusNelsonConditioning`) and the killed-walk discrete Dirichlet Green
function `latticeDirichletGreenRegion` (`LatticeDirichletGreenBase`) on any bounded continuum
region `Ω ⊆ (0, L/2)²` at even lattice size `N ≥ 4`:

- `finToInt2D`, `latQuarterSites`, `latQuarterSitesEquiv`: exact bijection between quarter-torus
  lattice sites `latQuarterSites L N Ω ⊆ latQuarterTorus N` and `latticeSites (L / N) Ω ⊆ ℤ²`.
- `latDirCovMat_eq_latticeDirichletGreen`: entrywise identity
  `latDirCovMat L m N hN (latQuarterSites L N Ω) i j = latticeDirichletGreenRegion (L / N) m Ω (finToInt2D i) (finToInt2D j)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- Lift a discrete torus site `(i, j) ∈ Fin N × Fin N` to `ℤ × ℤ`. -/
def finToInt2D {N : ℕ} (x : Fin N × Fin N) : ℤ × ℤ := ((x.1.1 : ℤ), (x.2.1 : ℤ))

/-- Quarter-torus lattice sites inside a continuum region `Ω ⊆ ℝ²`. -/
def latQuarterSites (L : ℝ) (N : ℕ) (Ω : Set (ℝ × ℝ)) : Finset (Fin N × Fin N) := by
  classical exact (latQuarterTorus N).filter fun x => latticeScale (latSpacing L N) (finToInt2D x) ∈ Ω

theorem latQuarterSites_subset_quarter (L : ℝ) (N : ℕ) (Ω : Set (ℝ × ℝ)) :
    latQuarterSites L N Ω ⊆ latQuarterTorus N := by
  classical exact Finset.filter_subset _ _

theorem mem_latQuarterSites {L : ℝ} {N : ℕ} {Ω : Set (ℝ × ℝ)} {x : Fin N × Fin N} :
    x ∈ latQuarterSites L N Ω ↔
      x ∈ latQuarterTorus N ∧ latticeScale (latSpacing L N) (finToInt2D x) ∈ Ω := by
  classical simp [latQuarterSites]

theorem latQuarterSites_mono {L : ℝ} {N : ℕ} {Ω₁ Ω₂ : Set (ℝ × ℝ)} (hsub : Ω₁ ⊆ Ω₂) :
    latQuarterSites L N Ω₁ ⊆ latQuarterSites L N Ω₂ := fun _ hx =>
  mem_latQuarterSites.mpr ⟨(mem_latQuarterSites.mp hx).1, hsub (mem_latQuarterSites.mp hx).2⟩

/-- For any bounded `Ω ⊆ (0, L/2)²` and even `N ≥ 4`, `finToInt2D` gives an exact bijection
between `latQuarterSites L N Ω` and `latticeSites (latSpacing L N) Ω`. -/
theorem finToInt2D_mem_latticeSites_iff {L : ℝ} (hL : 0 < L) {N : ℕ} (hN4 : 4 ≤ N) (hNeven : N % 2 = 0)
    {Ω : Set (ℝ × ℝ)} (hΩb : Bornology.IsBounded Ω)
    (hΩsub : Ω ⊆ Set.Ioo (0 : ℝ) (L / 2) ×ˢ Set.Ioo (0 : ℝ) (L / 2)) {z : ℤ × ℤ} :
    z ∈ latticeSites (latSpacing L N) Ω ↔
      ∃ x ∈ latQuarterSites L N Ω, finToInt2D x = z := by
  have hN1 : 1 ≤ N := by omega
  have hδ : 0 < latSpacing L N := latSpacing_pos hL hN1
  rw [mem_latticeSites hδ hΩb]
  constructor
  · intro hz
    have hmem := hΩsub hz
    have hN2 : (L / 2 : ℝ) = latSpacing L N * ((N / 2 : ℕ) : ℝ) := by
      unfold latSpacing
      have hNne : (N : ℝ) ≠ 0 := by positivity
      have h2M : 2 * ((N / 2 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast (by omega : 2 * (N / 2) = N)
      field_simp [hNne]; linarith
    have hz1_pos : (0 : ℝ) < (z.1 : ℝ) := pos_of_mul_pos_right hmem.1.1 hδ.le
    have hz2_pos : (0 : ℝ) < (z.2 : ℝ) := pos_of_mul_pos_right hmem.2.1 hδ.le
    have hz1_lt : (z.1 : ℝ) < ((N / 2 : ℕ) : ℝ) := by
      have h := hmem.1.2; rw [hN2] at h; exact lt_of_mul_lt_mul_left h hδ.le
    have hz2_lt : (z.2 : ℝ) < ((N / 2 : ℕ) : ℝ) := by
      have h := hmem.2.2; rw [hN2] at h; exact lt_of_mul_lt_mul_left h hδ.le
    have hz1Z : 1 ≤ z.1 ∧ z.1 < ((N / 2 : ℕ) : ℤ) :=
      ⟨by have := Int.cast_pos.mp hz1_pos; omega,
       (Int.cast_lt (R := ℝ)).mp (by rw [Int.cast_natCast]; exact hz1_lt)⟩
    have hz2Z : 1 ≤ z.2 ∧ z.2 < ((N / 2 : ℕ) : ℤ) :=
      ⟨by have := Int.cast_pos.mp hz2_pos; omega,
       (Int.cast_lt (R := ℝ)).mp (by rw [Int.cast_natCast]; exact hz2_lt)⟩
    let x : Fin N × Fin N := (⟨z.1.toNat, by omega⟩, ⟨z.2.toNat, by omega⟩)
    have hx_eq : finToInt2D x = z := Prod.ext (by simp [x, finToInt2D]; omega) (by simp [x, finToInt2D]; omega)
    refine ⟨x, mem_latQuarterSites.mpr ⟨?_, hx_eq.symm ▸ hz⟩, hx_eq⟩
    simp only [latQuarterTorus, Finset.mem_filter, Finset.mem_univ, true_and, x]; omega
  · rintro ⟨x, hx, rfl⟩
    exact (mem_latQuarterSites.mp hx).2

/-- Exact equivalence between `↥(latQuarterSites L N Ω)` and `↥(latticeSites (latSpacing L N) Ω)`. -/
def latQuarterSitesEquiv {L : ℝ} (hL : 0 < L) {N : ℕ} (hN4 : 4 ≤ N) (hNeven : N % 2 = 0)
    {Ω : Set (ℝ × ℝ)} (hΩb : Bornology.IsBounded Ω)
    (hΩsub : Ω ⊆ Set.Ioo (0 : ℝ) (L / 2) ×ˢ Set.Ioo (0 : ℝ) (L / 2)) :
    ↥(latQuarterSites L N Ω) ≃ ↥(latticeSites (latSpacing L N) Ω) where
  toFun x := ⟨finToInt2D x.1, (finToInt2D_mem_latticeSites_iff hL hN4 hNeven hΩb hΩsub).mpr ⟨x.1, x.2, rfl⟩⟩
  invFun z :=
    let h := (finToInt2D_mem_latticeSites_iff hL hN4 hNeven hΩb hΩsub).mp z.2
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  left_inv x := by
    apply Subtype.ext
    have hspec := (Classical.choose_spec ((finToInt2D_mem_latticeSites_iff hL hN4 hNeven hΩb hΩsub).mp
      ((finToInt2D_mem_latticeSites_iff hL hN4 hNeven hΩb hΩsub).mpr ⟨x.1, x.2, rfl⟩))).2
    have h1 := Int.ofNat.inj (congrArg Prod.fst hspec)
    have h2 := Int.ofNat.inj (congrArg Prod.snd hspec)
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  right_inv z := by
    apply Subtype.ext
    exact (Classical.choose_spec ((finToInt2D_mem_latticeSites_iff hL hN4 hNeven hΩb hΩsub).mp z.2)).2

private lemma adj_sum_eq_ite (a1 a2 b1 b2 : ℕ) :
    (if b1 = a1 + 1 ∧ b2 = a2 then (1 : ℝ) else 0) + (if b1 + 1 = a1 ∧ b2 = a2 then 1 else 0) +
    (if b1 = a1 ∧ b2 = a2 + 1 then 1 else 0) + (if b1 = a1 ∧ b2 + 1 = a2 then 1 else 0) =
    if (b1 = a1 + 1 ∧ b2 = a2) ∨ (b1 + 1 = a1 ∧ b2 = a2) ∨ (b1 = a1 ∧ b2 = a2 + 1) ∨ (b1 = a1 ∧ b2 + 1 = a2) then 1 else 0 := by
  by_cases c1 : b1 = a1 + 1 ∧ b2 = a2
  · rw [if_pos c1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (Or.inl c1)]; norm_num
  · by_cases c2 : b1 + 1 = a1 ∧ b2 = a2
    · rw [if_neg c1, if_pos c2, if_neg (by omega), if_neg (by omega), if_pos (Or.inr (Or.inl c2))]; norm_num
    · by_cases c3 : b1 = a1 ∧ b2 = a2 + 1
      · rw [if_neg c1, if_neg c2, if_pos c3, if_neg (by omega), if_pos (Or.inr (Or.inr (Or.inl c3)))]; norm_num
      · by_cases c4 : b1 = a1 ∧ b2 + 1 = a2
        · rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4, if_pos (Or.inr (Or.inr (Or.inr c4)))]; norm_num
        · rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4,
            if_neg (by rintro (h | h | h | h) <;> [exact c1 h; exact c2 h; exact c3 h; exact c4 h])]; norm_num

private lemma latTorusAdj_eq_isNN_on_quarter {N : ℕ} (hN4 : 4 ≤ N)
    {x y : Fin N × Fin N} (hx : x ∈ latQuarterTorus N) (hy : y ∈ latQuarterTorus N) :
    latTorusAdj N (by omega) x y = if isNN (finToInt2D x) (finToInt2D y) then 1 else 0 := by
  have hN1 : 1 ≤ N := by omega
  simp only [latQuarterTorus, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  set a1 : ℕ := x.1.1; set a2 : ℕ := x.2.1; set b1 : ℕ := y.1.1; set b2 : ℕ := y.2.1
  have hinc1 : (finInc hN1 x.1).1 = a1 + 1 := Nat.mod_eq_of_lt (by omega)
  have hdec1 : (finDec hN1 x.1).1 = a1 - 1 := by
    simp only [finDec, show x.1.1 + N - 1 = (a1 - 1) + N by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  have hinc2 : (finInc hN1 x.2).1 = a2 + 1 := Nat.mod_eq_of_lt (by omega)
  have hdec2 : (finDec hN1 x.2).1 = a2 - 1 := by
    simp only [finDec, show x.2.1 + N - 1 = (a2 - 1) + N by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  have hp1 : (y = (finInc hN1 x.1, x.2)) ↔ (b1 = a1 + 1 ∧ b2 = a2) := by
    simp only [Prod.ext_iff, Fin.ext_iff, hinc1]; rfl
  have hp2 : (y = (finDec hN1 x.1, x.2)) ↔ (b1 + 1 = a1 ∧ b2 = a2) := by
    simp only [Prod.ext_iff, Fin.ext_iff, hdec1]; change (b1 = a1 - 1 ∧ b2 = a2) ↔ _; omega
  have hp3 : (y = (x.1, finInc hN1 x.2)) ↔ (b1 = a1 ∧ b2 = a2 + 1) := by
    simp only [Prod.ext_iff, Fin.ext_iff, hinc2]; rfl
  have hp4 : (y = (x.1, finDec hN1 x.2)) ↔ (b1 = a1 ∧ b2 + 1 = a2) := by
    simp only [Prod.ext_iff, Fin.ext_iff, hdec2]; change (b1 = a1 ∧ b2 = a2 - 1) ↔ _; omega
  have hnn : isNN (finToInt2D x) (finToInt2D y) ↔
      (b1 = a1 + 1 ∧ b2 = a2) ∨ (b1 + 1 = a1 ∧ b2 = a2) ∨
      (b1 = a1 ∧ b2 = a2 + 1) ∨ (b1 = a1 ∧ b2 + 1 = a2) := by
    simp only [isNN, nnDirs, finToInt2D, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    change (((a1 : ℤ) - (b1 : ℤ) = 1 ∧ (a2 : ℤ) - (b2 : ℤ) = 0) ∨
        ((a1 : ℤ) - (b1 : ℤ) = -1 ∧ (a2 : ℤ) - (b2 : ℤ) = 0) ∨
        ((a1 : ℤ) - (b1 : ℤ) = 0 ∧ (a2 : ℤ) - (b2 : ℤ) = 1) ∨
        ((a1 : ℤ) - (b1 : ℤ) = 0 ∧ (a2 : ℤ) - (b2 : ℤ) = -1)) ↔ _; omega
  unfold latTorusAdj; simp only [hp1, hp2, hp3, hp4, hnn]
  exact adj_sum_eq_ite a1 a2 b1 b2

/-- **Exact Quarter-Torus Dirichlet Green Matrix Identification:**
for any bounded `Ω ⊆ (0, L/2)²` and even `N ≥ 4`, the discrete torus Dirichlet covariance
`latDirCovMat L m N hN (latQuarterSites L N Ω)` equals `latticeDirichletGreenRegion (L / N) m Ω`
entrywise. -/
theorem latDirCovMat_eq_latticeDirichletGreen {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN4 : 4 ≤ N) (hNeven : N % 2 = 0)
    {Ω : Set (ℝ × ℝ)} (hΩb : Bornology.IsBounded Ω)
    (hΩsub : Ω ⊆ Set.Ioo (0 : ℝ) (L / 2) ×ˢ Set.Ioo (0 : ℝ) (L / 2))
    (i j : ↥(latQuarterSites L N Ω)) :
    latDirCovMat L m N (by omega) (latQuarterSites L N Ω) i j =
      latticeDirichletGreenRegion (latSpacing L N) m Ω (finToInt2D i.1) (finToInt2D j.1) := by
  have hN1 : 1 ≤ N := by omega
  have hδ : 0 < latSpacing L N := latSpacing_pos hL hN1
  let e := latQuarterSitesEquiv hL hN4 hNeven hΩb hΩsub
  let G : Matrix ↥(latQuarterSites L N Ω) ↥(latQuarterSites L N Ω) ℝ :=
    Matrix.of fun a b => latticeDirichletGreenRegion (latSpacing L N) m Ω (finToInt2D a.1) (finToInt2D b.1)
  have hprec : ∀ a b : ↥(latQuarterSites L N Ω),
      latDirPrecision L m N hN1 (latQuarterSites L N Ω) a b =
        latticePrecMat (latSpacing L N) m (latticeSites (latSpacing L N) Ω) (e a) (e b) := fun a b => by
    simp only [latDirPrecision, Matrix.submatrix_apply, latTorusPrecision, Matrix.of_apply,
      latticePrecMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      latticeAdjMat, e, latQuarterSitesEquiv, Equiv.coe_fn_mk]
    have haQ := latQuarterSites_subset_quarter L N Ω a.2
    have hbQ := latQuarterSites_subset_quarter L N Ω b.2
    rw [latTorusAdj_eq_isNN_on_quarter hN4 haQ hbQ]
    have heq : (a.1 = b.1) ↔ (⟨finToInt2D a.1, (finToInt2D_mem_latticeSites_iff hL hN4 hNeven hΩb hΩsub).mpr ⟨a.1, a.2, rfl⟩⟩ :
        ↥(latticeSites (latSpacing L N) Ω)) =
        ⟨finToInt2D b.1, (finToInt2D_mem_latticeSites_iff hL hN4 hNeven hΩb hΩsub).mpr ⟨b.1, b.2, rfl⟩⟩ := by
      simp only [Subtype.ext_iff, finToInt2D, Prod.ext_iff, Fin.ext_iff]; omega
    by_cases h : a.1 = b.1
    · rw [if_pos h, if_pos (heq.mp h), mul_one]
    · rw [if_neg h, if_neg (mt heq.mpr h), mul_zero]
  have hmul : latDirPrecision L m N hN1 (latQuarterSites L N Ω) * G = 1 := by
    ext a b
    simp only [Matrix.mul_apply, G, Matrix.of_apply, Matrix.one_apply]
    have hsum : ∑ c : ↥(latQuarterSites L N Ω),
        latDirPrecision L m N hN1 (latQuarterSites L N Ω) a c *
          latticeDirichletGreenRegion (latSpacing L N) m Ω (finToInt2D c.1) (finToInt2D b.1) =
        ∑ w : ↥(latticeSites (latSpacing L N) Ω),
          latticePrecMat (latSpacing L N) m (latticeSites (latSpacing L N) Ω) (e a) w *
            latticeDirichletGreenMat (latSpacing L N) m (latticeSites (latSpacing L N) Ω) w (e b) :=
      Fintype.sum_equiv e _ _ fun c => by rw [hprec a c]; rfl
    rw [hsum]
    have hinv := congrFun (congrFun (latticePrecMat_mul_green hδ hm (latticeSites (latSpacing L N) Ω)) (e a)) (e b)
    simp only [Matrix.mul_apply, Matrix.one_apply] at hinv
    rw [hinv]; simp [e.injective.eq_iff]
  have heq : latDirCovMat L m N hN1 (latQuarterSites L N Ω) = G := by
    have h1 := congrArg (latDirCovMat L m N hN1 (latQuarterSites L N Ω) * ·) hmul
    rw [← Matrix.mul_assoc, latDirCov_mul_precision hL hm hN1, Matrix.one_mul, Matrix.mul_one] at h1
    exact h1.symm
  exact congrFun (congrFun heq i) j

end

end SymmetryPhysics.QFT2D.Phi42D
