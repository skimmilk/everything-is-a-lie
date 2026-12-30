/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.AbelianAndCluster.Z2D4BulkLimit
import SymmetryPhysics.LatticeGauge.FradkinShenker.Z2Base

/-!
# 4D `ℤ₂` Lattice Gauge Theory: Griffiths–Kelly–Sherman (GKS-I/II) Inequalities & Unconditional Bulk Limit

Derives the ferromagnetic Griffiths–Kelly–Sherman inequalities (GKS-I, GKS-II, and coupling
monotonicity) for 4D pure `ℤ₂` Wilson lattice gauge theory with arbitrary nonnegative plaquette
couplings `J : Plaq4D L → ℝ` directly from the general `ℤ₂` Griffiths inequalities in
`FradkinShenker/Z2Base.lean`, yielding for **EVERY `β ≥ 0`**:

1. **GKS-I & GKS-II (`gks1_4D`, `gks2_4D`):** Nonnegativity of all Wilson-loop expectations and
   positive correlation `⟨W_A⟩_J ⟨W_B⟩_J ≤ ⟨W_{A △ B}⟩_J` for all `J ≥ 0`.
2. **Coupling & Volume Monotonicity (`wilsonRectBulkExpect_mono_beta`,
   `wilsonRectBulkExpect_mono_box`):** `⟨W_{R×T}⟩_Λ(β)` is monotone non-decreasing in both
   `β ≥ 0` and finite box `[lo, lo + L] ⊆ [lo', lo' + L']`.
3. **Unconditional `ℤ⁴` Bulk Limit for All `β ≥ 0` (`tendsto_wilsonRectBulk_centeredBox_all_beta`,
   `tendsto_wilsonRectBulk_arbitrary_exhaustion_all_beta`,
   `wilsonRectBulkLimit_translation_invariant_all_beta`):** For EVERY `β ≥ 0`,
   `wilsonRectBulkExpect` converges along centered cubes `[-n, n]⁴` and along ANY exhaustion
   `IsExhaustionZ4` to the unique, `ℤ⁴`-translation-invariant, coupling-monotone bulk limit
   `wilsonRectBulkLimit v₀ R T β ∈ [(tanh β)^(R*T), 1]`.
-/

namespace SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.FradkinShenkerZ2
open Filter Topology
open scoped BigOperators

/-! ### 1. Inhomogeneous Plaquette-Coupling Measure & GKS Instantiation -/

section GKS
variable {L : Fin 4 → ℕ}

/-- Boltzmann weight with inhomogeneous plaquette couplings `J : Plaq4D L → ℝ`. -/
noncomputable def boltzmannGen4D (J : Plaq4D L → ℝ) (U : Z2Config4D L) : ℝ :=
  Real.exp (∑ p : Plaq4D L, J p * z2Spin (plaqZ2_4D U p))

/-- Partition function for inhomogeneous plaquette couplings `J`. -/
noncomputable def partitionFnGen4D (J : Plaq4D L → ℝ) : ℝ :=
  ∑ U : Z2Config4D L, boltzmannGen4D J U

/-- Expectation of `wilsonSurface4D A` under inhomogeneous plaquette couplings `J`. -/
noncomputable def expectGen4D (J : Plaq4D L → ℝ) (A : Finset (Plaq4D L)) : ℝ :=
  (∑ U : Z2Config4D L, wilsonSurface4D A U * boltzmannGen4D J U) / partitionFnGen4D J

/-- Interaction coupling on `Finset (Link4D L)` induced by inhomogeneous plaquette couplings `J`. -/
def plaqCoupling4D (J : Plaq4D L → ℝ) (S : Finset (Link4D L)) : ℝ :=
  ∑ p : Plaq4D L, if plaq4DEdges p = S then J p else 0

/-- Support of the mod-2 boundary `∂A` as a subset of links in `[0, L]`. -/
def boundaryLinks4D (A : Finset (Plaq4D L)) : Finset (Link4D L) :=
  Finset.univ.filter (fun e => boundary4D A e = 1)

lemma plaqCoupling4D_nonneg {J : Plaq4D L → ℝ} (hJ : ∀ p, 0 ≤ J p) (S : Finset (Link4D L)) :
    0 ≤ plaqCoupling4D J S :=
  Finset.sum_nonneg fun p _ => by split_ifs; exacts [hJ p, le_rfl]

lemma plaqCoupling4D_mono {J₁ J₂ : Plaq4D L → ℝ} (hLe : ∀ p, J₁ p ≤ J₂ p) (S : Finset (Link4D L)) :
    plaqCoupling4D J₁ S ≤ plaqCoupling4D J₂ S :=
  Finset.sum_le_sum fun p _ => by split_ifs; exacts [hLe p, le_rfl]

lemma wilsonSurface4D_eq_spinProd (A : Finset (Plaq4D L)) (U : Z2Config4D L) :
    wilsonSurface4D A U = spinProd U (boundaryLinks4D A) := by
  rw [wilsonSurface4D_eq_plaq_prod, ← z2Spin_sum, sum_plaqZ2_4D_eq_sum_boundary4D, spinProd, ← z2Spin_sum]
  congr 1; rw [boundaryLinks4D, Finset.sum_filter]
  exact Finset.sum_congr rfl fun e _ => by rcases z2_cases (boundary4D A e) with h | h <;> simp [h]

lemma boundaryLinks4D_symmDiff (A B : Finset (Plaq4D L)) :
    boundaryLinks4D (symmDiff A B) = symmDiff (boundaryLinks4D A) (boundaryLinks4D B) := by
  ext e
  simp only [boundaryLinks4D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, boundary4D_symmDiff]
  rcases z2_cases (boundary4D A e) with hA | hA <;> rcases z2_cases (boundary4D B e) with hB | hB <;>
    simp [hA, hB, z2_add_self]

lemma boltzmannGen4D_eq_gksWeight (J : Plaq4D L → ℝ) (U : Z2Config4D L) :
    boltzmannGen4D J U = gksWeight (plaqCoupling4D J) U := by
  simp only [boltzmannGen4D, gksWeight, plaqCoupling4D]; congr 1
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => by simp [spinProd, plaqZ2_4D, z2Spin_sum]

lemma expectGen4D_eq_gksExpect (J : Plaq4D L → ℝ) (A : Finset (Plaq4D L)) :
    expectGen4D J A = gksExpect (plaqCoupling4D J) (boundaryLinks4D A) := by
  simp only [expectGen4D, gksExpect, partitionFnGen4D, gksZ, boltzmannGen4D_eq_gksWeight, wilsonSurface4D_eq_spinProd]

lemma boltzmannGen4D_const (β : ℝ) (U : Z2Config4D L) :
    boltzmannGen4D (fun _ => β) U = boltzmannWeight4D β U := by
  simp only [boltzmannGen4D, boltzmannWeight4D, Finset.mul_sum]

lemma expectGen4D_const (β : ℝ) (A : Finset (Plaq4D L)) :
    expectGen4D (fun _ => β) A = wilsonSurfaceExpect4D L A β := by
  simp only [expectGen4D, wilsonSurfaceExpect4D, partitionFnGen4D, partitionFn4D, boltzmannGen4D_const]

/-- **First Griffiths Inequality (GKS-I):** For all `J ≥ 0` and all `A`, `0 ≤ expectGen4D J A`. -/
theorem gks1_4D {J : Plaq4D L → ℝ} (hJ : ∀ p, 0 ≤ J p) (A : Finset (Plaq4D L)) :
    0 ≤ expectGen4D J A := by
  rw [expectGen4D_eq_gksExpect]; exact gks_first_inequality (plaqCoupling4D_nonneg hJ) _

/-- **Second Griffiths Inequality (GKS-II):** For all `J ≥ 0` and all `A, B`,
`expectGen4D J A * expectGen4D J B ≤ expectGen4D J (symmDiff A B)`. -/
theorem gks2_4D {J : Plaq4D L → ℝ} (hJ : ∀ p, 0 ≤ J p) (A B : Finset (Plaq4D L)) :
    expectGen4D J A * expectGen4D J B ≤ expectGen4D J (symmDiff A B) := by
  rw [expectGen4D_eq_gksExpect, expectGen4D_eq_gksExpect, expectGen4D_eq_gksExpect, boundaryLinks4D_symmDiff]
  exact gks_second_inequality (plaqCoupling4D_nonneg hJ) _ _

/-- **GKS Coupling Monotonicity:** Increasing any nonnegative plaquette couplings `J₁ ≤ J₂`
monotonically increases every Wilson-loop expectation `expectGen4D J₁ A ≤ expectGen4D J₂ A`. -/
theorem expectGen4D_mono {J₁ J₂ : Plaq4D L → ℝ} (hJ₁ : ∀ p, 0 ≤ J₁ p) (hLe : ∀ p, J₁ p ≤ J₂ p)
    (A : Finset (Plaq4D L)) : expectGen4D J₁ A ≤ expectGen4D J₂ A := by
  rw [expectGen4D_eq_gksExpect, expectGen4D_eq_gksExpect]
  exact gks_mono (plaqCoupling4D_nonneg hJ₁) (plaqCoupling4D_mono hLe) _

private lemma wilsonSurface4D_le_one (A : Finset (Plaq4D L)) (U : Z2Config4D L) :
    wilsonSurface4D A U ≤ 1 := by
  rw [wilsonSurface4D_eq_spinProd]
  rcases spinProd_cases U (boundaryLinks4D A) with h | h <;> linarith

private lemma boltzmannGen4D_expand (J : Plaq4D L → ℝ) (U : Z2Config4D L) :
    boltzmannGen4D J U = (∏ p : Plaq4D L, Real.cosh (J p)) *
      ∑ S : Finset (Plaq4D L), (∏ p ∈ S, Real.tanh (J p)) * spinProd U (boundaryLinks4D S) := by
  have hE : ∀ p : Plaq4D L, Real.exp (J p * z2Spin (plaqZ2_4D U p)) =
      Real.cosh (J p) * (Real.tanh (J p) * z2Spin (plaqZ2_4D U p) + 1) := fun p => by
    rw [exp_mul_z2Spin, Real.tanh_eq_sinh_div_cosh]; have hC := ne_of_gt (Real.cosh_pos (J p)); field_simp [hC]; ring
  rw [boltzmannGen4D, Real.exp_sum]; simp_rw [hE, Finset.prod_mul_distrib]; congr 1
  rw [Finset.prod_add, show (Finset.univ : Finset (Plaq4D L)).powerset = Finset.univ by ext S; simp]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, ← wilsonSurface4D_eq_plaq_prod, wilsonSurface4D_eq_spinProd]

/-- Exact inhomogeneous character expansion for `∑ U, W_A(U) * boltzmannGen4D J U`. -/
theorem sum_wilsonSurface4D_mul_boltzmannGen4D_eq (J : Plaq4D L → ℝ) (A : Finset (Plaq4D L)) :
    (∑ U : Z2Config4D L, wilsonSurface4D A U * boltzmannGen4D J U) =
      (Fintype.card (Z2Config4D L) : ℝ) * (∏ p : Plaq4D L, Real.cosh (J p)) *
        ∑ S ∈ spanningSurfaces4D A, ∏ p ∈ S, Real.tanh (J p) := by
  have hTerm : ∀ U : Z2Config4D L, wilsonSurface4D A U * boltzmannGen4D J U =
      (∏ p : Plaq4D L, Real.cosh (J p)) *
        ∑ S : Finset (Plaq4D L), (∏ p ∈ S, Real.tanh (J p)) *
          spinProd U (symmDiff (boundaryLinks4D A) (boundaryLinks4D S)) := fun U => by
    rw [boltzmannGen4D_expand, mul_left_comm, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_left_comm, wilsonSurface4D_eq_spinProd, spinProd_mul_eq_symmDiff]
  simp_rw [hTerm]; rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  have hSel : (∑ S : Finset (Plaq4D L), (∏ p ∈ S, Real.tanh (J p)) *
        ∑ U : Z2Config4D L, spinProd U (symmDiff (boundaryLinks4D A) (boundaryLinks4D S))) =
      (Fintype.card (Z2Config4D L) : ℝ) * ∑ S ∈ spanningSurfaces4D A, ∏ p ∈ S, Real.tanh (J p) := by
    rw [Finset.mul_sum, spanningSurfaces4D, Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ => ?_
    rw [sum_spinProd_eq]
    have hIff : symmDiff (boundaryLinks4D A) (boundaryLinks4D S) = ∅ ↔ ∀ e : Link4D L, boundary4D S e = boundary4D A e := by
      rw [← Finset.bot_eq_empty, symmDiff_eq_bot]; constructor
      · intro hEq e
        have hMem : e ∈ boundaryLinks4D A ↔ e ∈ boundaryLinks4D S := by rw [hEq]
        simp only [boundaryLinks4D, Finset.mem_filter, Finset.mem_univ, true_and] at hMem
        rcases z2_cases (boundary4D A e) with hA | hA <;> rcases z2_cases (boundary4D S e) with hS | hS <;> simp_all
      · intro hEq; ext e; simp [boundaryLinks4D, hEq e]
    by_cases hSpan : ∀ e : Link4D L, boundary4D S e = boundary4D A e
    · rw [if_pos (hIff.mpr hSpan), if_pos hSpan, mul_comm]
    · rw [if_neg (fun h => hSpan (hIff.mp h)), if_neg hSpan, mul_zero]
  rw [hSel]; ring

/-- Exact inhomogeneous character ratio for `expectGen4D J A`. -/
theorem expectGen4D_eq_character_ratio (J : Plaq4D L → ℝ) (A : Finset (Plaq4D L)) :
    expectGen4D J A =
      (∑ S ∈ spanningSurfaces4D A, ∏ p ∈ S, Real.tanh (J p)) /
      (∑ C ∈ closedSurfaces4D L, ∏ p ∈ C, Real.tanh (J p)) := by
  have hCEq : closedSurfaces4D L = spanningSurfaces4D ∅ := by ext S; simp [closedSurfaces4D, spanningSurfaces4D, boundary4D]
  have hDen : partitionFnGen4D J = (Fintype.card (Z2Config4D L) : ℝ) * (∏ p : Plaq4D L, Real.cosh (J p)) *
      ∑ C ∈ closedSurfaces4D L, ∏ p ∈ C, Real.tanh (J p) := by
    have h0 := sum_wilsonSurface4D_mul_boltzmannGen4D_eq J ∅
    have hW0 : ∀ U : Z2Config4D L, wilsonSurface4D ∅ U = 1 := fun U => by simp [wilsonSurface4D_eq_plaq_prod]
    simp_rw [hW0, one_mul] at h0; rw [partitionFnGen4D, h0, hCEq]
  rw [expectGen4D, sum_wilsonSurface4D_mul_boltzmannGen4D_eq, hDen]
  have hC : (Fintype.card (Z2Config4D L) : ℝ) * (∏ p : Plaq4D L, Real.cosh (J p)) ≠ 0 :=
    ne_of_gt (mul_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩))
      (Finset.prod_pos fun p _ => Real.cosh_pos (J p)))
  exact mul_div_mul_left _ _ hC

end GKS

/-! ### 2. Monotonicity in Coupling `β` & Box Volume `B₁ ⊆ B₂` -/

theorem wilsonSurfaceExpect4D_mono_beta {L : Fin 4 → ℕ} (A : Finset (Plaq4D L))
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hLe : β₁ ≤ β₂) :
    wilsonSurfaceExpect4D L A β₁ ≤ wilsonSurfaceExpect4D L A β₂ := by
  rw [← expectGen4D_const, ← expectGen4D_const]
  exact expectGen4D_mono (fun _ => hβ₁) (fun _ => hLe) A

theorem wilsonRectBulkExpect_mono_beta (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hLe : β₁ ≤ β₂) :
    wilsonRectBulkExpect lo L v₀ R T β₁ ≤ wilsonRectBulkExpect lo L v₀ R T β₂ := by
  unfold wilsonRectBulkExpect; split_ifs
  · exact wilsonSurfaceExpect4D_mono_beta _ hβ₁ hLe
  · exact le_rfl

lemma wilsonSurfaceExpect4D_le_one {L : Fin 4 → ℕ} (A : Finset (Plaq4D L)) (β : ℝ) :
    wilsonSurfaceExpect4D L A β ≤ 1 := by
  rw [wilsonSurfaceExpect4D, div_le_one (partitionFn4D_pos L β), partitionFn4D]
  refine Finset.sum_le_sum fun U _ => ?_
  have hW := wilsonSurface4D_le_one A U; have hPos := Real.exp_pos (β * ∑ p : Plaq4D L, z2Spin (plaqZ2_4D U p))
  change wilsonSurface4D A U * Real.exp _ ≤ Real.exp _; nlinarith

theorem wilsonRectBulkExpect_le_one (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ) (β : ℝ) :
    wilsonRectBulkExpect lo L v₀ R T β ≤ 1 := by
  unfold wilsonRectBulkExpect; split_ifs
  · exact wilsonSurfaceExpect4D_le_one _ β
  · exact zero_le_one

private lemma spanning_sum_eq_ambient (lo : SiteZ4) (L : Fin 4 → ℕ) (A : Finset (Plaq4D L)) (w : PlaqZ4 → ℝ) :
    (∑ S ∈ spanningSurfaces4D A, ∏ p ∈ S, w (shiftedEmbedPlaq4D lo p)) =
      ∑ S ∈ spanningSurfacesIn (shiftedBoxPlaqs lo L) (A.map (shiftedEmbedPlaq4D lo)), ∏ p ∈ S, w p := by
  classical
  refine Finset.sum_bij (fun S _ => S.map (shiftedEmbedPlaq4D lo)) ?_ ?_ ?_ (fun S _ => by rw [Finset.prod_map])
  · intro S hS; refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rw [shiftedBoxPlaqs_eq_map]; exact Finset.map_subset_map.mpr (Finset.subset_univ S)), fun e => ?_⟩
    by_cases hr : ∃ e' : Link4D L, shiftedEmbedLink4D lo e' = e
    · rcases hr with ⟨e', rfl⟩; rw [boundaryZ4_shiftedMap_embedLink, boundaryZ4_shiftedMap_embedLink]; exact (Finset.mem_filter.mp hS).2 e'
    · rw [boundaryZ4_shiftedMap_eq_zero_of_not_range lo S (fun e' h => hr ⟨e', h⟩), boundaryZ4_shiftedMap_eq_zero_of_not_range lo A (fun e' h => hr ⟨e', h⟩)]
  · intro S₁ _ S₂ _ hEq; ext p; simpa [Finset.mem_map] using congrArg (fun X : Finset PlaqZ4 => shiftedEmbedPlaq4D lo p ∈ X) hEq
  · intro S hS; rcases Finset.mem_filter.mp hS with ⟨hSub, hBdry⟩
    let X : Finset (Plaq4D L) := Finset.univ.filter (fun p => shiftedEmbedPlaq4D lo p ∈ S)
    have hMap : X.map (shiftedEmbedPlaq4D lo) = S := by
      ext q; simp only [X, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨p, hp, hEq⟩ => hEq ▸ hp, fun hq => by
        have hq' := Finset.mem_powerset.mp hSub hq; rw [shiftedBoxPlaqs_eq_map] at hq'
        rcases Finset.mem_map.mp hq' with ⟨p, _, rfl⟩; exact ⟨p, hq, rfl⟩⟩
    exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => by
      rw [← boundaryZ4_shiftedMap_embedLink lo X, ← boundaryZ4_shiftedMap_embedLink lo A, hMap]; exact hBdry _⟩, hMap⟩

/-- **GKS-II Volume Monotonicity:** Enlarging the finite box `[lo₁, lo₁ + L₁] ⊆ [lo₂, lo₂ + L₂]`
monotonically increases `wilsonRectBulkExpect` for every `β ≥ 0`. -/
theorem wilsonRectBulkExpect_mono_box {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLe lo₁ L₁ lo₂ L₂) {v₀ : SiteZ4} {R T : ℕ} (hIn1 : RectInBox lo₁ L₁ v₀ R T)
    {β : ℝ} (hβ : 0 ≤ β) :
    wilsonRectBulkExpect lo₁ L₁ v₀ R T β ≤ wilsonRectBulkExpect lo₂ L₂ v₀ R T β := by
  classical
  have hIn2 : RectInBox lo₂ L₂ v₀ R T := by
    have h0 := h12 0; have h1 := h12 1; have h2 := h12 2; have h3 := h12 3
    rcases hIn1 with ⟨a0, b0, a1, b1, a2, b2, a3, b3⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  set A₁ := shiftedRectPlaq4D (L := L₁) (v₀ 0 - lo₁ 0).toNat (v₀ 1 - lo₁ 1).toNat R T
    (by have := hIn1.1; have := hIn1.2.1; omega) (by have := hIn1.2.2.1; have := hIn1.2.2.2.1; omega)
    ⟨(v₀ 2 - lo₁ 2).toNat, by have := hIn1.2.2.2.2.1; have := hIn1.2.2.2.2.2.1; omega⟩
    ⟨(v₀ 3 - lo₁ 3).toNat, by have := hIn1.2.2.2.2.2.2.1; have := hIn1.2.2.2.2.2.2.2; omega⟩
  set A₂ := shiftedRectPlaq4D (L := L₂) (v₀ 0 - lo₂ 0).toNat (v₀ 1 - lo₂ 1).toNat R T
    (by have := hIn2.1; have := hIn2.2.1; omega) (by have := hIn2.2.2.1; have := hIn2.2.2.2.1; omega)
    ⟨(v₀ 2 - lo₂ 2).toNat, by have := hIn2.2.2.2.2.1; have := hIn2.2.2.2.2.2.1; omega⟩
    ⟨(v₀ 3 - lo₂ 3).toNat, by have := hIn2.2.2.2.2.2.2.1; have := hIn2.2.2.2.2.2.2.2; omega⟩
  let J₁ : Plaq4D L₂ → ℝ := fun p => if shiftedEmbedPlaq4D lo₂ p ∈ shiftedBoxPlaqs lo₁ L₁ then β else 0
  have hMono : expectGen4D J₁ A₂ ≤ expectGen4D (fun _ => β) A₂ :=
    expectGen4D_mono (fun p => by dsimp [J₁]; split_ifs <;> linarith) (fun p => by dsimp [J₁]; split_ifs <;> linarith) A₂
  have hSubU : shiftedBoxPlaqs lo₁ L₁ ⊆ shiftedBoxPlaqs lo₂ L₂ := shiftedBoxPlaqs_mono h12
  have hEq : expectGen4D J₁ A₂ = wilsonRectBulkExpect lo₁ L₁ v₀ R T β := by
    let w : PlaqZ4 → ℝ := fun p => if p ∈ shiftedBoxPlaqs lo₁ L₁ then Real.tanh β else 0
    have hwJ : ∀ p : Plaq4D L₂, Real.tanh (J₁ p) = w (shiftedEmbedPlaq4D lo₂ p) := fun p => by
      dsimp only [J₁, w]; split_ifs <;> simp
    have hSpanDrop : ∀ (rect : Finset PlaqZ4),
        (∑ S ∈ spanningSurfacesIn (shiftedBoxPlaqs lo₂ L₂) rect, ∏ p ∈ S, w p) =
          ∑ S ∈ spanningSurfacesIn (shiftedBoxPlaqs lo₁ L₁) rect, (Real.tanh β) ^ S.card := fun rect => by
      have hSubS : spanningSurfacesIn (shiftedBoxPlaqs lo₁ L₁) rect ⊆ spanningSurfacesIn (shiftedBoxPlaqs lo₂ L₂) rect :=
        fun S hS => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1).trans hSubU), (Finset.mem_filter.mp hS).2⟩
      rw [← Finset.sum_subset hSubS]
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hSub1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
        rw [Finset.prod_congr rfl fun p hp => show w p = Real.tanh β by simp [w, hSub1 hp], Finset.prod_const]
      · intro S hS2 hNot1
        have hNotSub : ¬ S ⊆ shiftedBoxPlaqs lo₁ L₁ := fun hSub =>
          hNot1 (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSub, (Finset.mem_filter.mp hS2).2⟩)
        rcases Finset.not_subset.mp hNotSub with ⟨p₀, hp₀S, hp₀Not⟩
        exact Finset.prod_eq_zero hp₀S (by simp [w, hp₀Not])
    have hCEq1 : closedSurfaces4D L₁ = spanningSurfaces4D (∅ : Finset (Plaq4D L₁)) := by
      ext S; simp [closedSurfaces4D, spanningSurfaces4D, boundary4D]
    have hCEq2 : closedSurfaces4D L₂ = spanningSurfaces4D (∅ : Finset (Plaq4D L₂)) := by
      ext S; simp [closedSurfaces4D, spanningSurfaces4D, boundary4D]
    rw [expectGen4D_eq_character_ratio, wilsonRectBulkExpect, dif_pos hIn1, wilsonSurfaceExpect4D_eq_ratio]
    simp_rw [hwJ]
    rw [hCEq2, hCEq1, spanning_sum_eq_ambient lo₂ L₂ A₂ w, spanning_sum_eq_ambient lo₂ L₂ ∅ w,
      shiftedRectPlaq4D_map_eq lo₂ L₂ v₀ R T hIn2, Finset.map_empty, hSpanDrop, hSpanDrop]
    have hR1 := spanning_sum_eq_ambient lo₁ L₁ A₁ (fun _ => Real.tanh β)
    have hC1 := spanning_sum_eq_ambient lo₁ L₁ ∅ (fun _ => Real.tanh β)
    simp only [Finset.prod_const, Finset.map_empty] at hR1 hC1
    rw [shiftedRectPlaq4D_map_eq lo₁ L₁ v₀ R T hIn1] at hR1
    rw [hR1, hC1]
  rw [← hEq, wilsonRectBulkExpect, dif_pos hIn2, ← expectGen4D_const]; exact hMono

/-! ### 3. Unconditional `ℤ⁴` Bulk Limit, Exhaustion Independence & Translation Invariance (`∀ β ≥ 0`) -/

private lemma rectInBox_of_boxLe_zero {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T : ℕ}
    (hLe : BoxLe (loopPadLo v₀ 0) (loopPadL R T 0) lo L) : RectInBox lo L v₀ R T := by
  have h0 := hLe 0; have h1 := hLe 1; have h2 := hLe 2; have h3 := hLe 3
  simp [loopPadLo, loopPadL] at h0 h1 h2 h3
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **Unconditional Bulk Convergence Along Centered Cubes (`∀ β ≥ 0`):** By GKS-II volume
monotonicity and the uniform upper bound `≤ 1`, `wilsonRectBulkExpect` on `[-n, n]⁴` converges
for EVERY `β ≥ 0` to `wilsonRectBulkLimit v₀ R T β`. -/
theorem tendsto_wilsonRectBulk_centeredBox_all_beta (v₀ : SiteZ4) (R T : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun n => wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β) atTop
      (nhds (wilsonRectBulkLimit v₀ R T β)) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (isExhaustionZ4_centeredBox.eventually_boxLe (loopPadLo v₀ 0) (loopPadL R T 0))
  let f : ℕ → ℝ := fun k => wilsonRectBulkExpect (centeredBox (k + N₀)).lo (centeredBox (k + N₀)).L v₀ R T β
  have hMono : Monotone f := fun a b hab => by
    have hBox : BoxLe (centeredBox (a + N₀)).lo (centeredBox (a + N₀)).L (centeredBox (b + N₀)).lo (centeredBox (b + N₀)).L := fun ρ => by
      simp [centeredBox]; omega
    exact wilsonRectBulkExpect_mono_box hBox (rectInBox_of_boxLe_zero (hN₀ (a + N₀) (by omega))) hβ
  have hBdd : BddAbove (Set.range f) := ⟨1, by rintro _ ⟨k, rfl⟩; exact wilsonRectBulkExpect_le_one _ _ _ _ _ _⟩
  have hLimShift : Tendsto f atTop (nhds (⨆ k, f k)) := tendsto_atTop_ciSup hMono hBdd
  have hLim : Tendsto (fun n => wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β) atTop (nhds (⨆ k, f k)) :=
    (tendsto_add_atTop_iff_nat N₀).mp hLimShift
  rw [wilsonRectBulkLimit, hLim.limUnder_eq]; exact hLim

/-- **Unconditional Finite-to-Infinite Volume Bound (`∀ β ≥ 0`):** Every finite box containing
`(v₀, R, T)` lies below the bulk limit `wilsonRectBulkLimit v₀ R T β ≤ 1`. -/
theorem wilsonRectBulkExpect_le_limit_all_beta (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ)
    (hIn : RectInBox lo L v₀ R T) {β : ℝ} (hβ : 0 ≤ β) :
    wilsonRectBulkExpect lo L v₀ R T β ≤ wilsonRectBulkLimit v₀ R T β := by
  have hLim := tendsto_wilsonRectBulk_centeredBox_all_beta v₀ R T hβ
  have hEv : ∀ᶠ n in atTop, wilsonRectBulkExpect lo L v₀ R T β ≤
      wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β := by
    filter_upwards [isExhaustionZ4_centeredBox.eventually_boxLe lo L] with n hLe
    exact wilsonRectBulkExpect_mono_box hLe hIn hβ
  exact ge_of_tendsto hLim hEv

/-- **Unconditional Exhaustion Independence (`∀ β ≥ 0`):** For ANY sequence of boxes exhausting
`ℤ⁴`, `wilsonRectBulkExpect` converges to the exact same `wilsonRectBulkLimit v₀ R T β`. -/
theorem tendsto_wilsonRectBulk_arbitrary_exhaustion_all_beta
    (loSeq : ℕ → SiteZ4) (LSeq : ℕ → (Fin 4 → ℕ)) (hEx : IsExhaustionZ4 loSeq LSeq)
    (v₀ : SiteZ4) (R T : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun k => wilsonRectBulkExpect (loSeq k) (LSeq k) v₀ R T β) atTop
      (nhds (wilsonRectBulkLimit v₀ R T β)) := by
  have hLimC := tendsto_wilsonRectBulk_centeredBox_all_beta v₀ R T hβ
  rw [Metric.tendsto_atTop] at hLimC ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ := hLimC ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (isExhaustionZ4_centeredBox.eventually_boxLe (loopPadLo v₀ 0) (loopPadL R T 0))
  set n := max N₁ N₀
  have hInN : RectInBox (centeredBox n).lo (centeredBox n).L v₀ R T := rectInBox_of_boxLe_zero (hN₀ n (le_max_right _ _))
  have hCloseN : |wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β - wilsonRectBulkLimit v₀ R T β| < ε := by
    simpa [Real.dist_eq] using hN₁ n (le_max_left _ _)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hEx.eventually_boxLe (centeredBox n).lo (centeredBox n).L)
  refine ⟨K, fun k hk => ?_⟩
  have hLe1 : wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β ≤
      wilsonRectBulkExpect (loSeq k) (LSeq k) v₀ R T β := wilsonRectBulkExpect_mono_box (hK k hk) hInN hβ
  have hInK : RectInBox (loSeq k) (LSeq k) v₀ R T := by
    have hBox := hK k hk
    have h0 := hBox 0; have h1 := hBox 1; have h2 := hBox 2; have h3 := hBox 3
    rcases hInN with ⟨a0, b0, a1, b1, a2, b2, a3, b3⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hLe2 : wilsonRectBulkExpect (loSeq k) (LSeq k) v₀ R T β ≤ wilsonRectBulkLimit v₀ R T β :=
    wilsonRectBulkExpect_le_limit_all_beta (loSeq k) (LSeq k) v₀ R T hInK hβ
  rw [abs_lt] at hCloseN; rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Unconditional Full `ℤ⁴` Translation Invariance (`∀ β ≥ 0`).** -/
theorem wilsonRectBulkLimit_translation_invariant_all_beta (v₀ w : SiteZ4) (R T : ℕ)
    {β : ℝ} (hβ : 0 ≤ β) :
    wilsonRectBulkLimit (shiftSiteZ4 w v₀) R T β = wilsonRectBulkLimit v₀ R T β := by
  have h1 := tendsto_wilsonRectBulk_arbitrary_exhaustion_all_beta
    (fun n => shiftSiteZ4 w (centeredBox n).lo) (fun n => (centeredBox n).L)
    (isExhaustionZ4_shiftedCenteredBox w) (shiftSiteZ4 w v₀) R T hβ
  have h2 := tendsto_wilsonRectBulk_centeredBox_all_beta v₀ R T hβ
  have hEqFun : (fun n => wilsonRectBulkExpect (shiftSiteZ4 w (centeredBox n).lo) (centeredBox n).L (shiftSiteZ4 w v₀) R T β) =
      (fun n => wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β) :=
    funext fun n => wilsonRectBulkExpect_translate (centeredBox n).lo (centeredBox n).L v₀ w R T β
  rw [hEqFun] at h1; exact tendsto_nhds_unique h1 h2

/-- **Unconditional Coupling Monotonicity of the Bulk Limit (`∀ 0 ≤ β₁ ≤ β₂`).** -/
theorem wilsonRectBulkLimit_mono_beta (v₀ : SiteZ4) (R T : ℕ) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hLe : β₁ ≤ β₂) :
    wilsonRectBulkLimit v₀ R T β₁ ≤ wilsonRectBulkLimit v₀ R T β₂ :=
  le_of_tendsto_of_tendsto (tendsto_wilsonRectBulk_centeredBox_all_beta v₀ R T hβ₁)
    (tendsto_wilsonRectBulk_centeredBox_all_beta v₀ R T (hβ₁.trans hLe))
    (Eventually.of_forall fun _ => wilsonRectBulkExpect_mono_beta _ _ v₀ R T hβ₁ hLe)

/-- Universal bounds `(tanh β)^(R*T) ≤ wilsonRectBulkLimit v₀ R T β ≤ 1` for every `β ≥ 0`. -/
theorem wilsonRectBulkLimit_bounds_all_beta (v₀ : SiteZ4) (R T : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    (Real.tanh β) ^ (R * T) ≤ wilsonRectBulkLimit v₀ R T β ∧ wilsonRectBulkLimit v₀ R T β ≤ 1 := by
  have hLim := tendsto_wilsonRectBulk_centeredBox_all_beta v₀ R T hβ
  have hLow : ∀ᶠ n in atTop, (Real.tanh β) ^ (R * T) ≤ wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β := by
    filter_upwards [isExhaustionZ4_centeredBox.eventually_boxLe (loopPadLo v₀ 0) (loopPadL R T 0)] with n hLe
    have hIn := rectInBox_of_boxLe_zero hLe
    rw [wilsonRectBulkExpect, dif_pos hIn]
    have h := wilsonSurfaceExpect4D_ge_tanh_pow (centeredBox n).L
      (shiftedRectPlaq4D (v₀ 0 - (centeredBox n).lo 0).toNat (v₀ 1 - (centeredBox n).lo 1).toNat R T
        (by have := hIn.1; have := hIn.2.1; omega)
        (by have := hIn.2.2.1; have := hIn.2.2.2.1; omega)
        ⟨(v₀ 2 - (centeredBox n).lo 2).toNat, by have := hIn.2.2.2.2.1; have := hIn.2.2.2.2.2.1; omega⟩
        ⟨(v₀ 3 - (centeredBox n).lo 3).toNat, by have := hIn.2.2.2.2.2.2.1; have := hIn.2.2.2.2.2.2.2; omega⟩) hβ
    simpa [shiftedRectPlaq4D] using h
  exact ⟨ge_of_tendsto hLim hLow, le_of_tendsto hLim (Eventually.of_forall fun _ => wilsonRectBulkExpect_le_one _ _ _ _ _ _)⟩

end SymmetryPhysics.LatticeGauge.Z2Deconfinement
