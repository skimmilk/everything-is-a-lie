/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.MultiGroupOccamMenu
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exact `U(1)_X` Symmetry-Breaking Rank, Kinetic Mixing, `Z - Z'` Mixing, and Tree-Level `ΔT`

Derives the exact `3 × 3` neutral gauge-boson mass-squared matrix `M²(g, g', g_X, v)` in the
Cartan basis `(W³_μ, B_μ, X_μ)` directly from each `U(1)_X` model's scalar sector
`sc.map f.mkScalar`, establishing:
1. **Unbroken `U(1)_EM`:** `γ = (g', g, 0) ∈ ker M²` identically.
2. **Massless Extra-`U(1)` (`16` models `[.higgs]`, `[.higgs, .higgs]`):** `rank(M²) ≤ 1` and
   `dim ker(M²) ≥ 2` for all VEVs and couplings.
3. **Rank-2 (`8` models `[.higgs, .breaker]`):** `ker(M²) = span {γ}` and `rank(M²) = 2`.
4. **Exact Kinetic-Canonicalization + Weinberg Rotation (`|ε| < 1`) and `ε = 0` `Δρ` / `ΔT`:**
   canonicalizing `ℒ_kin = -(1/4) (W³)² - (1/4) B² - (1/4) X² - (ε/2) B X` via
   `B = B̂ - (ε / √(1 - ε²)) X̂`, `X = (1 / √(1 - ε²)) X̂` yields the exact `(Z_0, X̂)` mass-squared
   block with `M²_{Z_0 X̂} = -((δ - s_W ε) / √(1 - ε²)) M_{Z_0}²` (`δ = 2 q_H g_X / g_Z`). At
   `ε = 0`, proves exact all-orders `Δρ_tree (M_Φ² - M_Z²) = δ² M_{Z_0}²`, `Δρ_tree ≥ 0`
   (`> 0` for the `5` `q_H ≠ 0` models, `= 0` for the `3` `q_H = 0` models), asymptotic scaling
   `ΔT_tree = α⁻¹ δ² (M_Z² / M_{Z'}²) + O(M_Z⁴ / M_{Z'}⁴)`, and decoupling limits.
-/

open Matrix Filter Topology
open scoped Matrix

namespace EverythingIsALie.Translators.U1X
open EverythingIsALie.Occam
open SymmetryPhysics.Gauge.CertifiedAnomalyEnumerator
open SymmetryPhysics.Gauge.CertifiedReductive
open SymmetryPhysics.Lie

/-! ## 1. Scalar Neutral-Component Charges and `3 × 3` Neutral Gauge-Boson Mass Matrix -/

def scalarYNorm (s : ScalarMultipletSpec smBmLGroup 0) : ℚ := (s.u1Charges 0 : ℚ) / 6
def scalarQX (s : ScalarMultipletSpec smBmLGroup 0) : ℚ := (s.u1Charges 1 : ℚ)
def scalarHasNeutralVev (s : ScalarMultipletSpec smBmLGroup 0) : Bool :=
  !s.isReal && s.reps 0 == hwTrivial &&
    ((s.reps 1 == hwSUFund && s.u1Charges 0 == 3) || (s.reps 1 == hwTrivial && s.u1Charges 0 == 0))

/-- Every scalar in `u1XFamilyModels` has a neutral VEV direction `T_3 = -Y`, and every breaker
carries nonzero `U(1)_X` charge `q_Φ ≠ 0`. -/
theorem u1x_scalars_structural_properties :
    (∀ f ∈ allU1XFermions, ∀ s ∈ allU1XScalars, scalarHasNeutralVev (f.mkScalar s) = true) ∧
    (∀ f ∈ allU1XFermions, scalarYNorm (f.mkScalar .higgs) = 1 / 2 ∧
      scalarYNorm (f.mkScalar .breaker) = 0 ∧ scalarQX (f.mkScalar .breaker) ≠ 0) := by
  decide +kernel

/-- Neutral-component Cartan coupling vector `u_s = (-Y g, Y g', q_X g_X)` in `(W³_μ, B_μ, X_μ)`. -/
def neutralCouplingVec (g g' gX : ℝ) (s : ScalarMultipletSpec smBmLGroup 0) : Fin 3 → ℝ :=
  ![-(scalarYNorm s : ℝ) * g, (scalarYNorm s : ℝ) * g', (scalarQX s : ℝ) * gX]
/-- Exact `3 × 3` neutral gauge-boson mass-squared matrix `M² = ∑_k v_k² (u_k u_kᵀ)`. -/
def neutralMassSqMatrix (g g' gX : ℝ) (scalars : List (ScalarMultipletSpec smBmLGroup 0))
    (vevs : Fin scalars.length → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ k : Fin scalars.length, (vevs k) ^ 2 • Matrix.vecMulVec
    (neutralCouplingVec g g' gX (scalars.get k)) (neutralCouplingVec g g' gX (scalars.get k))
/-- Unnormalized photon eigenvector `γ = (g', g, 0)` and orthogonal second massless vector. -/
def photonVec (g g' : ℝ) : Fin 3 → ℝ := ![g', g, 0]
def masslessExtraVec (g g' gX qH : ℝ) : Fin 3 → ℝ := ![-2 * qH * gX * g, 2 * qH * gX * g', -(g ^ 2 + g' ^ 2)]
private lemma sum_fin_eq_one {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 1) (f : Fin n → α) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ := by subst hn; simp
private lemma sum_fin_eq_two {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 2) (f : Fin n → α) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by subst hn; simp [Fin.sum_univ_two]
private lemma vecMulVec_mulVec (u w : Fin 3 → ℝ) : Matrix.vecMulVec u u *ᵥ w = (u ⬝ᵥ w) • u := by
  ext i; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec, Fin.sum_univ_three]; ring
private lemma neutralCouplingVec_dot_photon (g g' gX : ℝ) (s : ScalarMultipletSpec smBmLGroup 0) :
    neutralCouplingVec g g' gX s ⬝ᵥ photonVec g g' = 0 := by
  simp [neutralCouplingVec, photonVec, dotProduct, Fin.sum_univ_three]; ring

/-- **Unbroken `U(1)_EM` Theorem:** `γ = (g', g, 0) ∈ ker M²` for every neutral-VEV scalar list. -/
theorem neutralMassSqMatrix_mulVec_photon (g g' gX : ℝ)
    (scalars : List (ScalarMultipletSpec smBmLGroup 0)) (vevs : Fin scalars.length → ℝ) :
    neutralMassSqMatrix g g' gX scalars vevs *ᵥ photonVec g g' = 0 := by
  unfold neutralMassSqMatrix; rw [Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.smul_mulVec, vecMulVec_mulVec, neutralCouplingVec_dot_photon, zero_smul, smul_zero]

/-! ## 2. Exact Massless Extra-`U(1)` Theorem (16 Models) and Rank-2 Theorem (8 Models) -/

private lemma rank_one_matrix_range_le (c : ℝ) (u : Fin 3 → ℝ) :
    LinearMap.range (c • Matrix.vecMulVec u u).mulVecLin ≤ Submodule.span ℝ {u} := by
  rintro _ ⟨w, rfl⟩; change (c • Matrix.vecMulVec u u) *ᵥ w ∈ Submodule.span ℝ {u}
  rw [Matrix.smul_mulVec, vecMulVec_mulVec, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

private lemma neutralMassSq_singleHiggs (f : U1XFermionTag) (g g' gX : ℝ)
    (vevs : Fin ([U1XScalarTag.higgs].map f.mkScalar).length → ℝ) :
    neutralMassSqMatrix g g' gX ([U1XScalarTag.higgs].map f.mkScalar) vevs =
      (vevs ⟨0, by simp⟩) ^ 2 • Matrix.vecMulVec (neutralCouplingVec g g' gX (f.mkScalar .higgs))
        (neutralCouplingVec g g' gX (f.mkScalar .higgs)) := by
  unfold neutralMassSqMatrix; rw [sum_fin_eq_one (by simp)]; rfl
private lemma neutralMassSq_twoHiggs (f : U1XFermionTag) (g g' gX : ℝ)
    (vevs : Fin ([U1XScalarTag.higgs, U1XScalarTag.higgs].map f.mkScalar).length → ℝ) :
    neutralMassSqMatrix g g' gX ([U1XScalarTag.higgs, U1XScalarTag.higgs].map f.mkScalar) vevs =
      ((vevs ⟨0, by simp⟩) ^ 2 + (vevs ⟨1, by simp⟩) ^ 2) • Matrix.vecMulVec
        (neutralCouplingVec g g' gX (f.mkScalar .higgs)) (neutralCouplingVec g g' gX (f.mkScalar .higgs)) := by
  unfold neutralMassSqMatrix; rw [sum_fin_eq_two (by simp), add_smul]; rfl
private lemma neutralMassSq_broken (f : U1XFermionTag) (g g' gX : ℝ)
    (vevs : Fin ([U1XScalarTag.higgs, U1XScalarTag.breaker].map f.mkScalar).length → ℝ) :
    neutralMassSqMatrix g g' gX ([U1XScalarTag.higgs, U1XScalarTag.breaker].map f.mkScalar) vevs =
      (vevs ⟨0, by simp⟩) ^ 2 • Matrix.vecMulVec (neutralCouplingVec g g' gX (f.mkScalar .higgs))
        (neutralCouplingVec g g' gX (f.mkScalar .higgs)) +
      (vevs ⟨1, by simp⟩) ^ 2 • Matrix.vecMulVec (neutralCouplingVec g g' gX (f.mkScalar .breaker))
        (neutralCouplingVec g g' gX (f.mkScalar .breaker)) := by
  unfold neutralMassSqMatrix; rw [sum_fin_eq_two (by simp)]; rfl

/-- **Exact Massless Extra-`U(1)` Theorem (`16` models):** for every `f ∈ allU1XFermions` and
every scalar sector without a singlet breaker (`[.higgs]` or `[.higgs, .higgs]`), `rank(M²) ≤ 1`
and `dim ker(M²) ≥ 2` for all VEVs and couplings, leaving both the photon `γ` and a nonzero
orthogonal second massless neutral gauge boson in `ker M²` whenever `g, g' > 0`. -/
theorem u1x_unbroken_extra_u1_rank_le_one :
    ∀ f ∈ allU1XFermions, ∀ sc ∈ ([[.higgs], [.higgs, .higgs]] : List (List U1XScalarTag)),
      ∀ (g g' gX : ℝ) (vevs : Fin (sc.map f.mkScalar).length → ℝ),
        let M := neutralMassSqMatrix g g' gX (sc.map f.mkScalar) vevs
        let qH : ℝ := (scalarQX (f.mkScalar .higgs) : ℝ)
        M *ᵥ photonVec g g' = 0 ∧
        M *ᵥ masslessExtraVec g g' gX qH = 0 ∧
        photonVec g g' ⬝ᵥ masslessExtraVec g g' gX qH = 0 ∧
        Module.finrank ℝ (LinearMap.range M.mulVecLin) ≤ 1 ∧
        2 ≤ Module.finrank ℝ (LinearMap.ker M.mulVecLin) ∧
        (0 < g → 0 < g' → photonVec g g' ≠ 0 ∧ masslessExtraVec g g' gX qH ≠ 0) := by
  intro f hf sc hsc g g' gX vevs
  have hY : (scalarYNorm (f.mkScalar .higgs) : ℝ) = 1 / 2 := by
    rw [(u1x_scalars_structural_properties.2 f hf).1]; norm_num
  set uH := neutralCouplingVec g g' gX (f.mkScalar .higgs)
  set qH : ℝ := (scalarQX (f.mkScalar .higgs) : ℝ)
  have hdot2 : uH ⬝ᵥ masslessExtraVec g g' gX qH = 0 := by
    simp [uH, neutralCouplingVec, masslessExtraVec, dotProduct, Fin.sum_univ_three, hY, qH]; ring
  have horth : photonVec g g' ⬝ᵥ masslessExtraVec g g' gX qH = 0 := by
    simp [photonVec, masslessExtraVec, dotProduct, Fin.sum_univ_three]; ring
  have hMform : ∃ c : ℝ,
      neutralMassSqMatrix g g' gX (sc.map f.mkScalar) vevs = c • Matrix.vecMulVec uH uH := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsc
    rcases hsc with rfl | rfl
    · exact ⟨_, neutralMassSq_singleHiggs f g g' gX vevs⟩
    · exact ⟨_, neutralMassSq_twoHiggs f g g' gX vevs⟩
  obtain ⟨c, hc⟩ := hMform
  have hrank : Module.finrank ℝ (LinearMap.range
      (neutralMassSqMatrix g g' gX (sc.map f.mkScalar) vevs).mulVecLin) ≤ 1 := by
    rw [hc]
    exact (Submodule.finrank_mono (rank_one_matrix_range_le c uH)).trans
      (by simpa using finrank_span_le_card ({uH} : Set (Fin 3 → ℝ)))
  have hker : 2 ≤ Module.finrank ℝ (LinearMap.ker
      (neutralMassSqMatrix g g' gX (sc.map f.mkScalar) vevs).mulVecLin) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (neutralMassSqMatrix g g' gX (sc.map f.mkScalar) vevs).mulVecLin
    rw [Module.finrank_fin_fun] at hrn; omega
  refine ⟨neutralMassSqMatrix_mulVec_photon g g' gX _ vevs, ?_, horth, hrank, hker, fun hg hg' => ?_⟩
  · rw [hc, Matrix.smul_mulVec, vecMulVec_mulVec, hdot2, zero_smul, smul_zero]
  · exact ⟨fun h0 => by have := congrFun h0 1; simp [photonVec] at this; linarith,
      fun h0 => by have := congrFun h0 2; simp [masslessExtraVec] at this; nlinarith⟩

/-- **Exact Rank-2 Theorem (`8` broken `[.higgs, .breaker]` models):** for `g, g', g_X > 0`,
`v_H ≠ 0`, `v_Φ ≠ 0`, `ker M² = span {γ}` (unique 1D photon kernel) and `rank M² = 2`. -/
theorem u1x_broken_rank_eq_two :
    ∀ f ∈ allU1XFermions,
      ∀ {g g' gX : ℝ} (vevs : Fin ([U1XScalarTag.higgs, .breaker].map f.mkScalar).length → ℝ),
        0 < g → 0 < g' → 0 < gX →
        vevs ⟨0, by simp⟩ ≠ 0 → vevs ⟨1, by simp⟩ ≠ 0 →
        let M := neutralMassSqMatrix g g' gX ([U1XScalarTag.higgs, .breaker].map f.mkScalar) vevs
        LinearMap.ker M.mulVecLin = Submodule.span ℝ {photonVec g g'} ∧
        Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 ∧
        Module.finrank ℝ (LinearMap.range M.mulVecLin) = 2 := by
  intro f hf g g' gX vevs hg hg' hgX hvH hvPhi
  have hprops := u1x_scalars_structural_properties.2 f hf
  have hYH : (scalarYNorm (f.mkScalar .higgs) : ℝ) = 1 / 2 := by rw [hprops.1]; norm_num
  have hYP : (scalarYNorm (f.mkScalar .breaker) : ℝ) = 0 := by rw [hprops.2.1]; norm_num
  have hqP : (scalarQX (f.mkScalar .breaker) : ℝ) ≠ 0 := by exact_mod_cast hprops.2.2
  set M := neutralMassSqMatrix g g' gX ([U1XScalarTag.higgs, .breaker].map f.mkScalar) vevs
  set uH := neutralCouplingVec g g' gX (f.mkScalar .higgs); set uP := neutralCouplingVec g g' gX (f.mkScalar .breaker)
  set vH := vevs ⟨0, by simp⟩; set vP := vevs ⟨1, by simp⟩
  have hM : M = vH ^ 2 • Matrix.vecMulVec uH uH + vP ^ 2 • Matrix.vecMulVec uP uP := neutralMassSq_broken f g g' gX vevs
  have hkerEq : LinearMap.ker M.mulVecLin = Submodule.span ℝ {photonVec g g'} := by
    ext w; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hw
      have hquad : w ⬝ᵥ (M *ᵥ w) = vH ^ 2 * (uH ⬝ᵥ w) ^ 2 + vP ^ 2 * (uP ⬝ᵥ w) ^ 2 := by
        rw [hM, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
            vecMulVec_mulVec, vecMulVec_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
            dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
            dotProduct_comm w uH, dotProduct_comm w uP]; ring
      have hq : vH ^ 2 * (uH ⬝ᵥ w) ^ 2 + vP ^ 2 * (uP ⬝ᵥ w) ^ 2 = 0 := by
        rw [← hquad, show M *ᵥ w = 0 from hw, dotProduct_zero]
      have h1 : vH ^ 2 * (uH ⬝ᵥ w) ^ 2 = 0 := by nlinarith [sq_nonneg (vH * (uH ⬝ᵥ w)), sq_nonneg (vP * (uP ⬝ᵥ w))]
      have h2 : vP ^ 2 * (uP ⬝ᵥ w) ^ 2 = 0 := by nlinarith [sq_nonneg (vH * (uH ⬝ᵥ w)), sq_nonneg (vP * (uP ⬝ᵥ w))]
      have huH0 : uH ⬝ᵥ w = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hvH))
      have huP0 : uP ⬝ᵥ w = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hvPhi))
      have hw2 : w 2 = 0 := (mul_eq_zero.mp (show (scalarQX (f.mkScalar .breaker) : ℝ) * gX * w 2 = 0 by
        simpa [uP, neutralCouplingVec, dotProduct, Fin.sum_univ_three, hYP] using huP0)).resolve_left (mul_ne_zero hqP hgX.ne')
      have hw01 : -(1 / 2 : ℝ) * g * w 0 + (1 / 2 : ℝ) * g' * w 1 = 0 := by
        simp [uH, neutralCouplingVec, dotProduct, Fin.sum_univ_three, hYH, hw2] at huH0; linarith
      refine ⟨w 1 / g, ?_⟩
      ext i; fin_cases i
      · change (w 1 / g) * g' = w 0; field_simp [hg.ne']; linarith
      · change (w 1 / g) * g = w 1; field_simp [hg.ne']
      · change (w 1 / g) * 0 = w 2; linarith
    · rintro ⟨a, rfl⟩
      change M *ᵥ (a • photonVec g g') = 0
      rw [Matrix.mulVec_smul, neutralMassSqMatrix_mulVec_photon, smul_zero]
  have hphNe : photonVec g g' ≠ 0 := fun h0 => by have := congrFun h0 1; simp [photonVec] at this; linarith
  have hkerDim : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by rw [hkerEq, finrank_span_singleton hphNe]
  have hrangeDim : Module.finrank ℝ (LinearMap.range M.mulVecLin) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin; rw [Module.finrank_fin_fun, hkerDim] at hrn; omega
  exact ⟨hkerEq, hkerDim, hrangeDim⟩

/-! ## 3. Exact Weinberg Rotation, `2 × 2` `(Z_0, X)` Mass Matrix, and Tree-Level `Δρ` / `ΔT` -/

noncomputable def gZOf (g g' : ℝ) : ℝ := Real.sqrt (g ^ 2 + g' ^ 2)
noncomputable def weinbergRot (g g' : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let gZ := gZOf g g'; !![g' / gZ, g / gZ, 0; g / gZ, -(g' / gZ), 0; 0, 0, 1]
theorem weinbergRot_mul_transpose {g g' : ℝ} (hpos : 0 < g ^ 2 + g' ^ 2) :
    weinbergRot g g' * (weinbergRot g g')ᵀ = 1 := by
  have hsq : (gZOf g g') ^ 2 = g ^ 2 + g' ^ 2 := Real.sq_sqrt hpos.le
  have hgZ : gZOf g g' ≠ 0 := fun h => by rw [h] at hsq; linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weinbergRot, Matrix.mul_apply, Fin.sum_univ_three] <;> (field_simp [hgZ]; try linarith)
def zxMassSqMatrix (mZ0Sq mPhiSq delta : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![mZ0Sq, -delta * mZ0Sq; -delta * mZ0Sq, mPhiSq + delta ^ 2 * mZ0Sq]
private lemma mul_vecMulVec_mul_transpose (O : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℝ) :
    O * Matrix.vecMulVec u u * Oᵀ = Matrix.vecMulVec (O *ᵥ u) (O *ᵥ u) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
/-- Neutral gauge kinetic metric `G_kin(ε)` for `-(1/4) (W³)² - (1/4) B² - (1/4) X² - (ε/2) B X`. -/
def kinMetric (eps : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, eps; 0, eps, 1]
/-- Exact kinetic-canonicalization matrix `K(ε)` (`B = B̂ - (ε/√(1-ε²)) X̂`, `X = (1/√(1-ε²)) X̂`). -/
noncomputable def kinMixMat (eps : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s := 1 / Real.sqrt (1 - eps ^ 2); !![1, 0, 0; 0, 1, -(eps * s); 0, 0, s]
theorem kinMixMat_canonicalizes {eps : ℝ} (heps : eps ^ 2 < 1) :
    (kinMixMat eps)ᵀ * kinMetric eps * kinMixMat eps = 1 := by
  have h1 : 0 < 1 - eps ^ 2 := sub_pos.mpr heps
  have hsq : Real.sqrt (1 - eps ^ 2) ^ 2 = 1 - eps ^ 2 := Real.sq_sqrt h1.le
  have hne : Real.sqrt (1 - eps ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kinMixMat, kinMetric, Matrix.mul_apply, Fin.sum_univ_three] <;>
    (field_simp [hne]; try nlinarith [hsq])

/-- Exact `3 × 3` kinetic-canonicalized + Weinberg-rotated mass-squared matrix for every broken
`[.higgs, .breaker]` model (`|ε| < 1`), showing the exact `M²_{Z_0 X̂} = -deltaEff · M_{Z_0}²`
off-diagonal coupling with `deltaEff = (δ - s_W ε) / √(1 - ε²)`. -/
theorem weinbergRot_kinMix_conj_broken_eq :
    ∀ f ∈ allU1XFermions,
      ∀ {g g' gX vH vPhi eps : ℝ}, 0 < g ^ 2 + g' ^ 2 → eps ^ 2 < 1 →
        let gZ := gZOf g g'
        let s := 1 / Real.sqrt (1 - eps ^ 2)
        let qH : ℝ := (scalarQX (f.mkScalar .higgs) : ℝ)
        let qP : ℝ := (scalarQX (f.mkScalar .breaker) : ℝ)
        let mZ0Sq := (1 / 4 : ℝ) * gZ ^ 2 * vH ^ 2
        let mPhiSq := (qP * gX * vPhi) ^ 2
        let deltaEff := (2 * qH * gX / gZ - (g' / gZ) * eps) * s
        let vevs : Fin ([U1XScalarTag.higgs, .breaker].map f.mkScalar).length → ℝ :=
          fun k => if k.val = 0 then vH else vPhi
        (weinbergRot g g' * (kinMixMat eps)ᵀ) *
          neutralMassSqMatrix g g' gX ([U1XScalarTag.higgs, .breaker].map f.mkScalar) vevs *
          (weinbergRot g g' * (kinMixMat eps)ᵀ)ᵀ =
          !![0, 0, 0;
             0, mZ0Sq, -deltaEff * mZ0Sq;
             0, -deltaEff * mZ0Sq, s ^ 2 * mPhiSq + deltaEff ^ 2 * mZ0Sq] := by
  intro f hf g g' gX vH vPhi eps hpos heps
  have hprops := u1x_scalars_structural_properties.2 f hf
  have hYH : (scalarYNorm (f.mkScalar .higgs) : ℝ) = 1 / 2 := by rw [hprops.1]; norm_num
  have hYP : (scalarYNorm (f.mkScalar .breaker) : ℝ) = 0 := by rw [hprops.2.1]; norm_num
  have hsq : (gZOf g g') ^ 2 = g ^ 2 + g' ^ 2 := Real.sq_sqrt hpos.le
  have hgZ : gZOf g g' ≠ 0 := fun h => by rw [h] at hsq; linarith
  have hrt : Real.sqrt (1 - eps ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr heps)).ne'
  dsimp only; rw [neutralMassSq_broken]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec_mul_transpose]
  have huH : (weinbergRot g g' * (kinMixMat eps)ᵀ) *ᵥ neutralCouplingVec g g' gX (f.mkScalar .higgs) =
      ![0, -(1 / 2 : ℝ) * gZOf g g',
        (1 / 2 : ℝ) * gZOf g g' * ((2 * (scalarQX (f.mkScalar .higgs) : ℝ) * gX / gZOf g g' -
          (g' / gZOf g g') * eps) * (1 / Real.sqrt (1 - eps ^ 2)))] := by
    ext i; fin_cases i <;>
      simp [weinbergRot, kinMixMat, neutralCouplingVec, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, hYH]
    · ring
    · field_simp [hgZ]; linarith [hsq]
    · field_simp [hgZ, hrt]; ring
  have huP : (weinbergRot g g' * (kinMixMat eps)ᵀ) *ᵥ neutralCouplingVec g g' gX (f.mkScalar .breaker) =
      ![0, 0, (1 / Real.sqrt (1 - eps ^ 2)) * ((scalarQX (f.mkScalar .breaker) : ℝ) * gX)] := by
    ext i; fin_cases i <;>
      simp [weinbergRot, kinMixMat, neutralCouplingVec, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, hYP]
  rw [huH, huP]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> (field_simp [hgZ, hrt]; ring)

/-- Zero-kinetic-mixing (`ε = 0`) block-diagonalization corollary into `0 ⊕ zxMassSqMatrix`. -/
theorem weinbergRot_conj_broken_eq :
    ∀ f ∈ allU1XFermions,
      ∀ {g g' gX vH vPhi : ℝ}, 0 < g ^ 2 + g' ^ 2 →
        let gZ := gZOf g g'
        let mZ0Sq := (1 / 4 : ℝ) * gZ ^ 2 * vH ^ 2
        let mPhiSq := ((scalarQX (f.mkScalar .breaker) : ℝ) * gX * vPhi) ^ 2
        let delta := 2 * (scalarQX (f.mkScalar .higgs) : ℝ) * gX / gZ
        let vevs : Fin ([U1XScalarTag.higgs, .breaker].map f.mkScalar).length → ℝ :=
          fun k => if k.val = 0 then vH else vPhi
        weinbergRot g g' *
          neutralMassSqMatrix g g' gX ([U1XScalarTag.higgs, .breaker].map f.mkScalar) vevs *
          (weinbergRot g g')ᵀ =
          !![0, 0, 0; 0, mZ0Sq, -delta * mZ0Sq; 0, -delta * mZ0Sq, mPhiSq + delta ^ 2 * mZ0Sq] := by
  intro f hf g g' gX vH vPhi hpos
  have h0 := weinbergRot_kinMix_conj_broken_eq f hf (gX := gX) (vH := vH) (vPhi := vPhi)
    (eps := 0) hpos (by norm_num)
  have hk0 : kinMixMat 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [kinMixMat]
  simpa [hk0] using h0

theorem zxMassSqMatrix_det_trace (mZ0Sq mPhiSq delta : ℝ) :
    Matrix.det (zxMassSqMatrix mZ0Sq mPhiSq delta) = mZ0Sq * mPhiSq ∧
    Matrix.trace (zxMassSqMatrix mZ0Sq mPhiSq delta) = (1 + delta ^ 2) * mZ0Sq + mPhiSq :=
  ⟨by simp [zxMassSqMatrix, Matrix.det_fin_two]; ring,
   by simp [zxMassSqMatrix, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring⟩

def zxDisc (mZ0Sq mPhiSq delta : ℝ) : ℝ := (mPhiSq + (delta ^ 2 - 1) * mZ0Sq) ^ 2 + 4 * delta ^ 2 * mZ0Sq ^ 2
noncomputable def mZSqEig (mZ0Sq mPhiSq delta : ℝ) : ℝ :=
  ((1 + delta ^ 2) * mZ0Sq + mPhiSq - Real.sqrt (zxDisc mZ0Sq mPhiSq delta)) / 2
noncomputable def mZPrimeSqEig (mZ0Sq mPhiSq delta : ℝ) : ℝ :=
  ((1 + delta ^ 2) * mZ0Sq + mPhiSq + Real.sqrt (zxDisc mZ0Sq mPhiSq delta)) / 2
noncomputable def mZPhysSq (mZ0Sq mPhiSq delta : ℝ) : ℝ := if delta = 0 then mZ0Sq else mZSqEig mZ0Sq mPhiSq delta
noncomputable def deltaRhoTree (mZ0Sq mPhiSq delta : ℝ) : ℝ := mZ0Sq / mZPhysSq mZ0Sq mPhiSq delta - 1
noncomputable def deltaTTree (alphaInv mZ0Sq mPhiSq delta : ℝ) : ℝ := alphaInv * deltaRhoTree mZ0Sq mPhiSq delta
theorem deltaRhoTree_zero {mZ0Sq mPhiSq : ℝ} (hm0 : mZ0Sq ≠ 0) : deltaRhoTree mZ0Sq mPhiSq 0 = 0 := by
  simp [deltaRhoTree, mZPhysSq, div_self hm0]
theorem deltaTTree_zero {alphaInv mZ0Sq mPhiSq : ℝ} (hm0 : mZ0Sq ≠ 0) : deltaTTree alphaInv mZ0Sq mPhiSq 0 = 0 := by
  rw [deltaTTree, deltaRhoTree_zero hm0, mul_zero]

theorem zx_eig_vieta (mZ0Sq mPhiSq delta : ℝ) :
    mZSqEig mZ0Sq mPhiSq delta + mZPrimeSqEig mZ0Sq mPhiSq delta =
      (1 + delta ^ 2) * mZ0Sq + mPhiSq ∧
    mZSqEig mZ0Sq mPhiSq delta * mZPrimeSqEig mZ0Sq mPhiSq delta = mZ0Sq * mPhiSq := by
  have hsq : Real.sqrt (zxDisc mZ0Sq mPhiSq delta) ^ 2 = zxDisc mZ0Sq mPhiSq delta :=
    Real.sq_sqrt (by unfold zxDisc; positivity)
  refine ⟨by unfold mZSqEig mZPrimeSqEig; ring, ?_⟩
  unfold mZSqEig mZPrimeSqEig
  have hmul :
      (((1 + delta ^ 2) * mZ0Sq + mPhiSq - Real.sqrt (zxDisc mZ0Sq mPhiSq delta)) / 2) *
      (((1 + delta ^ 2) * mZ0Sq + mPhiSq + Real.sqrt (zxDisc mZ0Sq mPhiSq delta)) / 2) =
      (((1 + delta ^ 2) * mZ0Sq + mPhiSq) ^ 2 - Real.sqrt (zxDisc mZ0Sq mPhiSq delta) ^ 2) / 4 := by
    ring
  rw [hmul, hsq]; unfold zxDisc; ring

/-- **Exact Eigenvalue Ordering, Exact Identity, and Strict Positivity for `δ ≠ 0`:**
whenever `M_{Z_0}², M_Φ² > 0` and `δ ≠ 0`, `0 < M_Z² < min(M_{Z_0}², M_Φ²)`,
`max(M_{Z_0}², M_Φ²) < M_{Z'}²`, `(M_{Z_0}² - M_Z²)(M_{Z'}² - M_{Z_0}²) = δ² M_{Z_0}⁴`,
`Δρ_tree · (M_Φ² - M_Z²) = δ² M_{Z_0}²`, and `0 < Δρ_tree`. -/
theorem deltaRhoTree_pos_of_ne_zero {mZ0Sq mPhiSq delta : ℝ}
    (hm0 : 0 < mZ0Sq) (hmP : 0 < mPhiSq) (hd : delta ≠ 0) :
    0 < mZSqEig mZ0Sq mPhiSq delta ∧ mZSqEig mZ0Sq mPhiSq delta < mZ0Sq ∧
    mZ0Sq < mZPrimeSqEig mZ0Sq mPhiSq delta ∧ mZSqEig mZ0Sq mPhiSq delta < mPhiSq ∧
    mPhiSq < mZPrimeSqEig mZ0Sq mPhiSq delta ∧
    (mZ0Sq - mZSqEig mZ0Sq mPhiSq delta) * (mZPrimeSqEig mZ0Sq mPhiSq delta - mZ0Sq) = delta ^ 2 * mZ0Sq ^ 2 ∧
    deltaRhoTree mZ0Sq mPhiSq delta * (mPhiSq - mZSqEig mZ0Sq mPhiSq delta) = delta ^ 2 * mZ0Sq ∧
    0 < deltaRhoTree mZ0Sq mPhiSq delta := by
  have hvieta := zx_eig_vieta mZ0Sq mPhiSq delta
  have hmZprime_pos : 0 < mZPrimeSqEig mZ0Sq mPhiSq delta := by
    unfold mZPrimeSqEig; linarith [Real.sqrt_nonneg (zxDisc mZ0Sq mPhiSq delta),
      show 0 < (1 + delta ^ 2) * mZ0Sq + mPhiSq by positivity]
  have hmZ_pos : 0 < mZSqEig mZ0Sq mPhiSq delta := by nlinarith [hvieta.2, mul_pos hm0 hmP]
  have hprodZ0 : (mZ0Sq - mZSqEig mZ0Sq mPhiSq delta) *
      (mZPrimeSqEig mZ0Sq mPhiSq delta - mZ0Sq) = delta ^ 2 * mZ0Sq ^ 2 := by nlinarith [hvieta.1, hvieta.2]
  have hprodZ0_pos : 0 < (mZ0Sq - mZSqEig mZ0Sq mPhiSq delta) *
      (mZPrimeSqEig mZ0Sq mPhiSq delta - mZ0Sq) := by rw [hprodZ0]; positivity
  have hmZ_lt_mZPrime : mZSqEig mZ0Sq mPhiSq delta < mZPrimeSqEig mZ0Sq mPhiSq delta := by
    unfold mZSqEig mZPrimeSqEig
    linarith [Real.sqrt_pos.mpr (show 0 < zxDisc mZ0Sq mPhiSq delta by unfold zxDisc; positivity)]
  have hmZ_lt_mZ0 : mZSqEig mZ0Sq mPhiSq delta < mZ0Sq := by by_contra hle; push Not at hle; nlinarith
  have hmZ0_lt_mZPrime : mZ0Sq < mZPrimeSqEig mZ0Sq mPhiSq delta := by nlinarith
  have hprodPhi_pos : 0 < (mPhiSq - mZSqEig mZ0Sq mPhiSq delta) *
      (mZPrimeSqEig mZ0Sq mPhiSq delta - mPhiSq) := by
    have : (mPhiSq - mZSqEig mZ0Sq mPhiSq delta) *
        (mZPrimeSqEig mZ0Sq mPhiSq delta - mPhiSq) = delta ^ 2 * mZ0Sq * mPhiSq := by nlinarith [hvieta.1, hvieta.2]
    rw [this]; positivity
  have hmZ_lt_mPhi : mZSqEig mZ0Sq mPhiSq delta < mPhiSq := by by_contra hle; push Not at hle; nlinarith
  have hmPhi_lt_mZPrime : mPhiSq < mZPrimeSqEig mZ0Sq mPhiSq delta := by nlinarith
  have hrho_id : deltaRhoTree mZ0Sq mPhiSq delta * (mPhiSq - mZSqEig mZ0Sq mPhiSq delta) = delta ^ 2 * mZ0Sq := by
    simp only [deltaRhoTree, mZPhysSq, hd, ↓reduceIte]
    have hchar : (mZSqEig mZ0Sq mPhiSq delta) ^ 2 -
        ((1 + delta ^ 2) * mZ0Sq + mPhiSq) * mZSqEig mZ0Sq mPhiSq delta + mZ0Sq * mPhiSq = 0 := by
      nlinarith [hvieta.1, hvieta.2]
    field_simp [hmZ_pos.ne']; nlinarith
  have hrho_pos : 0 < deltaRhoTree mZ0Sq mPhiSq delta := by
    simp only [deltaRhoTree, mZPhysSq, hd, ↓reduceIte]; linarith [(one_lt_div hmZ_pos).mpr hmZ_lt_mZ0]
  exact ⟨hmZ_pos, hmZ_lt_mZ0, hmZ0_lt_mZPrime, hmZ_lt_mPhi, hmPhi_lt_mZPrime, hprodZ0, hrho_id, hrho_pos⟩

theorem deltaRhoTree_nonneg {mZ0Sq mPhiSq delta : ℝ} (hm0 : 0 < mZ0Sq) (hmP : 0 < mPhiSq) :
    0 ≤ deltaRhoTree mZ0Sq mPhiSq delta := by
  by_cases hd : delta = 0
  · subst hd; rw [deltaRhoTree_zero hm0.ne']
  · exact (deltaRhoTree_pos_of_ne_zero hm0 hmP hd).2.2.2.2.2.2.2.le

/-- Exact closed-form quotient `Δρ_tree = δ² M_{Z_0}² / (M_Φ² - M_Z²)` when `δ ≠ 0`. -/
theorem deltaRhoTree_eq_div {mZ0Sq mPhiSq delta : ℝ}
    (hm0 : 0 < mZ0Sq) (hmP : 0 < mPhiSq) (hd : delta ≠ 0) :
    deltaRhoTree mZ0Sq mPhiSq delta = delta ^ 2 * mZ0Sq / (mPhiSq - mZSqEig mZ0Sq mPhiSq delta) := by
  have h := deltaRhoTree_pos_of_ne_zero hm0 hmP hd
  rw [eq_div_iff (sub_pos.mpr h.2.2.2.1).ne']; exact h.2.2.2.2.2.2.1

/-- **Exact Asymptotic Scaling `ΔT_tree = α⁻¹ δ² (M_Z² / M_{Z'}²) + O(M_Z⁴ / M_{Z'}⁴)`:**
proves the exact conservative lower bound `α⁻¹ δ² (M_Z² / M_{Z'}²) ≤ ΔT_tree` and the explicit
`O((M_{Z_0}² / M_Φ²)²)` / `O((M_Z² / M_{Z'}²)²)` remainder bounds for `M_Φ² ≥ 2 M_{Z_0}²`. -/
theorem deltaTTree_asymptotic_scaling {alphaInv mZ0Sq mPhiSq delta : ℝ}
    (ha : 0 < alphaInv) (hm0 : 0 < mZ0Sq) (hheavy : 2 * mZ0Sq ≤ mPhiSq) :
    let mZSq := mZSqEig mZ0Sq mPhiSq delta
    let mZPSq := mZPrimeSqEig mZ0Sq mPhiSq delta
    alphaInv * delta ^ 2 * (mZSq / mZPSq) ≤ deltaTTree alphaInv mZ0Sq mPhiSq delta ∧
    deltaTTree alphaInv mZ0Sq mPhiSq delta - alphaInv * delta ^ 2 * (mZSq / mZPSq) ≤
      alphaInv * delta ^ 2 * (2 + 4 * delta ^ 2) * (mZ0Sq / mPhiSq) ^ 2 ∧
    (2 * (1 + delta ^ 2) * mZ0Sq ≤ mPhiSq →
      deltaTTree alphaInv mZ0Sq mPhiSq delta - alphaInv * delta ^ 2 * (mZSq / mZPSq) ≤
        alphaInv * (9 * delta ^ 2 * (2 + 4 * delta ^ 2)) * (mZSq / mZPSq) ^ 2) := by
  have hmP : 0 < mPhiSq := by linarith
  by_cases hd : delta = 0
  · subst hd; simp [deltaTTree_zero hm0.ne']
  · have h := deltaRhoTree_pos_of_ne_zero hm0 hmP hd
    set mZSq := mZSqEig mZ0Sq mPhiSq delta; set mZPSq := mZPrimeSqEig mZ0Sq mPhiSq delta
    have hvieta := zx_eig_vieta mZ0Sq mPhiSq delta
    have hmZ_pos : 0 < mZSq := h.1; have hmZ_lt_m0 : mZSq < mZ0Sq := h.2.1
    have hmZP_pos : 0 < mZPSq := lt_trans hm0 h.2.2.1
    have hdiff_pos : 0 < mPhiSq - mZSq := sub_pos.mpr h.2.2.2.1
    have hrho_eq : deltaRhoTree mZ0Sq mPhiSq delta = delta ^ 2 * (mZ0Sq / (mPhiSq - mZSq)) := by
      rw [← mul_div_assoc]; exact deltaRhoTree_eq_div hm0 hmP hd
    have hratio_eq : mZSq / mZPSq = mZSq ^ 2 / (mZ0Sq * mPhiSq) := by
      field_simp [hmZP_pos.ne', hm0.ne', hmP.ne']; nlinarith [hvieta.2]
    have hrho_ge : delta ^ 2 * (mZSq / mZPSq) ≤ deltaRhoTree mZ0Sq mPhiSq delta := by
      rw [hrho_eq, hratio_eq]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg delta)
      rw [div_le_div_iff₀ (mul_pos hm0 hmP) hdiff_pos]; nlinarith [sq_nonneg (mZ0Sq - mZSq)]
    have hrho_le : deltaRhoTree mZ0Sq mPhiSq delta ≤ 2 * delta ^ 2 * (mZ0Sq / mPhiSq) := by
      rw [hrho_eq, show 2 * delta ^ 2 * (mZ0Sq / mPhiSq) = delta ^ 2 * ((2 * mZ0Sq) / mPhiSq) by ring]
      exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hdiff_pos hmP).mpr (by nlinarith)) (sq_nonneg delta)
    have hrem : deltaRhoTree mZ0Sq mPhiSq delta - delta ^ 2 * (mZSq / mZPSq) ≤
        delta ^ 2 * (2 + 4 * delta ^ 2) * (mZ0Sq / mPhiSq) ^ 2 := by
      have hp1 : mZ0Sq / (mPhiSq - mZSq) - mZ0Sq / mPhiSq ≤ 2 * (mZ0Sq / mPhiSq) ^ 2 := by
        have hid : mZ0Sq / (mPhiSq - mZSq) - mZ0Sq / mPhiSq =
            mZ0Sq * mZSq / (mPhiSq * (mPhiSq - mZSq)) := by field_simp [hdiff_pos.ne', hmP.ne']; ring
        rw [hid, show 2 * (mZ0Sq / mPhiSq) ^ 2 = (2 * mZ0Sq ^ 2) / mPhiSq ^ 2 by ring,
          div_le_div_iff₀ (mul_pos hmP hdiff_pos) (sq_pos_of_pos hmP)]
        have h1 := mul_le_mul_of_nonneg_right (show mZ0Sq * mZSq ≤ mZ0Sq ^ 2 by nlinarith) (sq_nonneg mPhiSq)
        have h3 := mul_le_mul_of_nonneg_left (show mPhiSq ^ 2 ≤ 2 * (mPhiSq * (mPhiSq - mZSq)) by nlinarith) (sq_nonneg mZ0Sq)
        linarith
      have hp2 : mZ0Sq / mPhiSq - mZSq ^ 2 / (mZ0Sq * mPhiSq) ≤ 4 * delta ^ 2 * (mZ0Sq / mPhiSq) ^ 2 := by
        have hstep1 : mZ0Sq / mPhiSq - mZSq ^ 2 / (mZ0Sq * mPhiSq) =
            (mZ0Sq - mZSq) * (mZ0Sq + mZSq) / (mZ0Sq * mPhiSq) := by field_simp [hm0.ne', hmP.ne']; ring
        have hdiff_mZ : mZ0Sq - mZSq = deltaRhoTree mZ0Sq mPhiSq delta * mZSq := by
          simp only [deltaRhoTree, mZPhysSq, hd, ↓reduceIte]
          change mZ0Sq - mZSq = (mZ0Sq / mZSq - 1) * mZSq; field_simp [hmZ_pos.ne']
        rw [hstep1, hdiff_mZ, div_le_iff₀ (mul_pos hm0 hmP)]
        have h2 := mul_le_mul hrho_le (show mZSq * (mZ0Sq + mZSq) ≤ 2 * mZ0Sq ^ 2 by nlinarith) (by positivity) (by positivity)
        have hrhs : 4 * delta ^ 2 * (mZ0Sq / mPhiSq) ^ 2 * (mZ0Sq * mPhiSq) =
            (2 * delta ^ 2 * (mZ0Sq / mPhiSq)) * (2 * mZ0Sq ^ 2) := by field_simp [hmP.ne']; ring
        linarith
      rw [hrho_eq, hratio_eq, ← mul_sub]
      have hmul := mul_le_mul_of_nonneg_left (show mZ0Sq / (mPhiSq - mZSq) -
        mZSq ^ 2 / (mZ0Sq * mPhiSq) ≤ (2 + 4 * delta ^ 2) * (mZ0Sq / mPhiSq) ^ 2 by linarith) (sq_nonneg delta)
      linarith
    refine ⟨by simpa [deltaTTree, mul_assoc] using mul_le_mul_of_nonneg_left hrho_ge ha.le,
      by have := mul_le_mul_of_nonneg_left hrem ha.le; unfold deltaTTree; linarith, fun hheavy2 => ?_⟩
    have hmZP_le : mZPSq ≤ (3 / 2 : ℝ) * mPhiSq := by linarith [hvieta.1]
    have hmZ_ge : (1 / 2 : ℝ) * mZ0Sq ≤ mZSq := by
      have h1 : deltaRhoTree mZ0Sq mPhiSq delta ≤ 1 := by
        have h2 : (2 * delta ^ 2 * mZ0Sq) / mPhiSq ≤ 1 := (div_le_one hmP).mpr (by nlinarith)
        linarith [show 2 * delta ^ 2 * (mZ0Sq / mPhiSq) = (2 * delta ^ 2 * mZ0Sq) / mPhiSq by ring]
      simp only [deltaRhoTree, mZPhysSq, hd, ↓reduceIte] at h1
      rw [sub_le_iff_le_add, div_le_iff₀ hmZ_pos] at h1; linarith
    have hratio_cmp : mZ0Sq / mPhiSq ≤ 3 * (mZSq / mZPSq) := by
      rw [show 3 * (mZSq / mZPSq) = (3 * mZSq) / mZPSq by ring, div_le_div_iff₀ hmP hmZP_pos]; nlinarith
    have hsq_cmp : (mZ0Sq / mPhiSq) ^ 2 ≤ 9 * (mZSq / mZPSq) ^ 2 := by
      have h0 : 0 ≤ mZ0Sq / mPhiSq := div_nonneg hm0.le hmP.le; nlinarith
    have hmul1 := mul_le_mul_of_nonneg_left hrem ha.le
    have hmul2 := mul_le_mul_of_nonneg_left hsq_cmp (show 0 ≤ alphaInv * delta ^ 2 * (2 + 4 * delta ^ 2) by positivity)
    unfold deltaTTree; linarith

/-- **Decoupling Limits for `ΔT_tree`:** `ΔT_tree → 0` as `M_Φ² → ∞` and as `g_X → 0`
(for `M_{Z_0}² < M_Φ²`). -/
theorem deltaTTree_decoupling_limits {alphaInv mZ0Sq mPhiSq gZ qH : ℝ}
    (ha : 0 < alphaInv) (hm0 : 0 < mZ0Sq) (hmP : mZ0Sq < mPhiSq) :
    (∀ delta : ℝ, Tendsto (fun M => deltaTTree alphaInv mZ0Sq M delta) atTop (𝓝 0)) ∧
    (∀ delta : ℝ, deltaTTree alphaInv mZ0Sq mPhiSq delta ≤
      alphaInv * delta ^ 2 * mZ0Sq / (mPhiSq - mZ0Sq)) ∧
    Tendsto (fun gX => deltaTTree alphaInv mZ0Sq mPhiSq (2 * qH * gX / gZ)) (𝓝 0) (𝓝 0) := by
  have hmP_pos : 0 < mPhiSq := lt_trans hm0 hmP
  have hgap_pos : 0 < mPhiSq - mZ0Sq := sub_pos.mpr hmP
  have hglob : ∀ delta : ℝ, deltaTTree alphaInv mZ0Sq mPhiSq delta ≤
      alphaInv * delta ^ 2 * mZ0Sq / (mPhiSq - mZ0Sq) := fun delta => by
    by_cases hd : delta = 0
    · subst hd; simp [deltaTTree_zero hm0.ne']
    · have h := deltaRhoTree_pos_of_ne_zero hm0 hmP_pos hd
      have hrho_le : deltaRhoTree mZ0Sq mPhiSq delta ≤ delta ^ 2 * mZ0Sq / (mPhiSq - mZ0Sq) := by
        rw [deltaRhoTree_eq_div hm0 hmP_pos hd]
        exact div_le_div_of_nonneg_left (by positivity) hgap_pos (by linarith [h.2.1])
      simpa [deltaTTree, mul_div_assoc, mul_assoc] using mul_le_mul_of_nonneg_left hrho_le ha.le
  refine ⟨fun delta => ?_, hglob, ?_⟩
  · refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun M : ℝ => (alphaInv * (2 * delta ^ 2 * mZ0Sq)) / M) atTop (𝓝 0))
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM
      exact mul_nonneg ha.le (deltaRhoTree_nonneg hm0 hM)
    · filter_upwards [Filter.eventually_ge_atTop (2 * mZ0Sq)] with M hM
      have hMP : 0 < M := by linarith
      by_cases hd : delta = 0
      · subst hd; simp [deltaTTree_zero hm0.ne']
      · have h := deltaRhoTree_pos_of_ne_zero hm0 hMP hd
        have hrho_le : deltaRhoTree mZ0Sq M delta ≤ (2 * delta ^ 2 * mZ0Sq) / M := by
          rw [deltaRhoTree_eq_div hm0 hMP hd,
            show (2 * delta ^ 2 * mZ0Sq) / M = delta ^ 2 * ((2 * mZ0Sq) / M) by ring, mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg delta)
          rw [div_le_div_iff₀ (sub_pos.mpr h.2.2.2.1) hMP]; nlinarith [h.2.1]
        simpa [deltaTTree, mul_div_assoc] using mul_le_mul_of_nonneg_left hrho_le ha.le
  · have hcont : Continuous (fun gX : ℝ =>
        alphaInv * (2 * qH * gX / gZ) ^ 2 * mZ0Sq / (mPhiSq - mZ0Sq)) := by fun_prop
    exact squeeze_zero (fun gX => mul_nonneg ha.le (deltaRhoTree_nonneg hm0 hmP_pos))
      (fun gX => hglob (2 * qH * gX / gZ)) (by simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto)

/-! ## 4. Model-Level `q_H` Dichotomy Across All 8 Fermion Assignments & Sanity Check -/

/-- Exact `q_H` partition of `allU1XFermions`: `3` zero-tree-mixing models (`q_H = 0`) vs.
`5` positive-tree-mixing models (`q_H ≠ 0`). -/
theorem u1x_broken_tree_mixing_dichotomy :
    (∀ f ∈ ([.univ 1 0 1, .lMuMinusLTau false, .lMuMinusLTau true] : List U1XFermionTag),
      scalarQX (f.mkScalar .higgs) = 0 ∧
      ∀ {alphaInv g g' gX vH vPhi : ℝ}, 0 < g → 0 < g' → 0 < gX → 0 < vH → 0 < vPhi →
        let gZ := gZOf g g'
        let delta := 2 * (scalarQX (f.mkScalar .higgs) : ℝ) * gX / gZ
        delta = 0 ∧ deltaTTree alphaInv ((1 / 4 : ℝ) * gZ ^ 2 * vH ^ 2)
          (((scalarQX (f.mkScalar .breaker) : ℝ) * gX * vPhi) ^ 2) delta = 0) ∧
    (∀ f ∈ ([.univ 1 1 1, .univ 1 (-1) 1, .univ 1 2 1, .univ 1 (-2) 1, .univ 5 (-2) 3] :
        List U1XFermionTag),
      scalarQX (f.mkScalar .higgs) ≠ 0 ∧
      ∀ {alphaInv g g' gX vH vPhi : ℝ},
        0 < alphaInv → 0 < g → 0 < g' → 0 < gX → 0 < vH → 0 < vPhi →
        let gZ := gZOf g g'
        let delta := 2 * (scalarQX (f.mkScalar .higgs) : ℝ) * gX / gZ
        delta ≠ 0 ∧ 0 < deltaTTree alphaInv ((1 / 4 : ℝ) * gZ ^ 2 * vH ^ 2)
          (((scalarQX (f.mkScalar .breaker) : ℝ) * gX * vPhi) ^ 2) delta) := by
  constructor
  · have hq0 : ∀ f ∈ ([.univ 1 0 1, .lMuMinusLTau false, .lMuMinusLTau true] : List U1XFermionTag),
      scalarQX (f.mkScalar .higgs) = 0 := by decide +kernel
    intro f hf; refine ⟨hq0 f hf, fun {alphaInv g g' gX vH vPhi} hg hg' hgX hvH hvPhi => ?_⟩
    have h0R : (scalarQX (f.mkScalar .higgs) : ℝ) = 0 := by exact_mod_cast hq0 f hf
    have hgZ : 0 < gZOf g g' := Real.sqrt_pos.mpr (by positivity)
    have hm0 : (0 : ℝ) < (1 / 4 : ℝ) * (gZOf g g') ^ 2 * vH ^ 2 := by positivity
    have hd0 : 2 * (scalarQX (f.mkScalar .higgs) : ℝ) * gX / gZOf g g' = 0 := by simp [h0R]
    exact ⟨hd0, by rw [hd0]; exact deltaTTree_zero hm0.ne'⟩
  · have hqne : ∀ f ∈ ([.univ 1 1 1, .univ 1 (-1) 1, .univ 1 2 1, .univ 1 (-2) 1, .univ 5 (-2) 3] :
      List U1XFermionTag), scalarQX (f.mkScalar .higgs) ≠ 0 ∧ scalarQX (f.mkScalar .breaker) ≠ 0 := by decide +kernel
    intro f hf; refine ⟨(hqne f hf).1, fun {alphaInv g g' gX vH vPhi} ha hg hg' hgX hvH hvPhi => ?_⟩
    have hqHR : (scalarQX (f.mkScalar .higgs) : ℝ) ≠ 0 := by exact_mod_cast (hqne f hf).1
    have hqPR : (scalarQX (f.mkScalar .breaker) : ℝ) ≠ 0 := by exact_mod_cast (hqne f hf).2
    have hgZ : 0 < gZOf g g' := Real.sqrt_pos.mpr (by positivity)
    have hm0 : 0 < (1 / 4 : ℝ) * (gZOf g g') ^ 2 * vH ^ 2 := by positivity
    have hmP : 0 < ((scalarQX (f.mkScalar .breaker) : ℝ) * gX * vPhi) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hqPR hgX.ne') hvPhi.ne')
    have hdne : 2 * (scalarQX (f.mkScalar .higgs) : ℝ) * gX / gZOf g g' ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hqHR) hgX.ne') hgZ.ne'
    exact ⟨hdne, mul_pos ha (deltaRhoTree_pos_of_ne_zero hm0 hmP hdne).2.2.2.2.2.2.2⟩

/-- **Non-Vacuous Sanity Check:** broken `SO(10)` `U(1)_X` (`q_H = -2`) at `M_{Z_0} = 91.19 GeV`,
`α⁻¹ = 127.95`, `g_Z = 0.74`, `g_X = 0.05`, `M_Φ = 2000 GeV` gives `ΔT_tree ∈ (0.01, 0.03)`. -/
theorem u1x_breaking_and_mixing_sanity_check :
    let mZ0Sq : ℝ := (9119 / 100 : ℝ) ^ 2; let mPhiSq : ℝ := (2000 : ℝ) ^ 2
    let alphaInv : ℝ := 12795 / 100; let deltaSO10 : ℝ := 2 * (-2 : ℝ) * (5 / 100) / (74 / 100)
    deltaTTree alphaInv mZ0Sq mPhiSq 0 = 0 ∧
    (1 / 100 : ℝ) < deltaTTree alphaInv mZ0Sq mPhiSq deltaSO10 ∧
    deltaTTree alphaInv mZ0Sq mPhiSq deltaSO10 < 3 / 100 := by
  set mZ0Sq : ℝ := (9119 / 100 : ℝ) ^ 2; set mPhiSq : ℝ := (2000 : ℝ) ^ 2
  set alphaInv : ℝ := 12795 / 100; set deltaSO10 : ℝ := 2 * (-2 : ℝ) * (5 / 100) / (74 / 100)
  have hm0 : 0 < mZ0Sq := by positivity
  have hmP : mZ0Sq < mPhiSq := by simp only [mZ0Sq, mPhiSq]; norm_num
  have ha : 0 < alphaInv := by positivity
  have hdne : deltaSO10 ≠ 0 := by simp only [deltaSO10]; norm_num
  have hdec := (deltaTTree_decoupling_limits (gZ := 74 / 100) (qH := -2) ha hm0 hmP).2.1 deltaSO10
  have hup : deltaTTree alphaInv mZ0Sq mPhiSq deltaSO10 < 3 / 100 :=
    lt_of_le_of_lt hdec (by simp only [alphaInv, deltaSO10, mZ0Sq, mPhiSq]; norm_num)
  have hlo : (1 / 100 : ℝ) < deltaTTree alphaInv mZ0Sq mPhiSq deltaSO10 := by
    have hex := deltaRhoTree_pos_of_ne_zero hm0 (lt_trans hm0 hmP) hdne
    have hrho_ge : deltaSO10 ^ 2 * mZ0Sq / mPhiSq ≤ deltaRhoTree mZ0Sq mPhiSq deltaSO10 := by
      rw [deltaRhoTree_eq_div hm0 (lt_trans hm0 hmP) hdne]
      exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hex.2.2.2.1) (by linarith [hex.1])
    have hnum : (1 / 100 : ℝ) < alphaInv * (deltaSO10 ^ 2 * mZ0Sq / mPhiSq) := by
      simp only [alphaInv, deltaSO10, mZ0Sq, mPhiSq]; norm_num
    unfold deltaTTree; nlinarith
  exact ⟨deltaTTree_zero hm0.ne', hlo, hup⟩

end EverythingIsALie.Translators.U1X
