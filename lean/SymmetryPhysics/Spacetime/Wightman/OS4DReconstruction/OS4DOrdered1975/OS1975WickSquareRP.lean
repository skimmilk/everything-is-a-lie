/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975WickSquareFubini
import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975HilbertSpace

/-!
# Strictly Time-Ordered Reflection Positivity for the 4D Wick Square `:φ²:`

Proves axiom `(E2)` (strictly time-ordered reflection positivity) for the 4D massive Wick-square
Schwinger distributions `wickSquareDist4D m` on `𝒮₀(ℝ^{4n})` and assembles the exact 1975
Osterwalder–Schrader system `wickSquareSystem1975 hm : OS1975SchwingerSystem4D`.

The proof decomposes every loop-free Wick pairing of `Θ(u) ++ v` by its number `r` of cross-lines
using `sum_loopFreePairing_eq_sum_partial` and applies `wickSquare_glue_integral_eq` to obtain the
exact Fock-space inner-product representation:

`evalOrderedPair (wickSquareDist4D m) u v`
`= ∑_{r < R} ((2 π)^{3 r} r!)⁻¹ ∫_{(ℝ³)^r} star (Ψ_r(u)(p)) · Ψ_r(v)(p) dμ_m^{\otimes r}(p)`.

Because `2 · G_m(z)²` is not locally integrable near `z = 0` (`not_integrableOn_wickSquare_twoPt`),
`wickSquareSystem1975 hm` gives a concrete 4D composite free-field witness accepted directly by the
1975 axioms on `𝒮₀(ℝ^{4n})` with no subtraction or choice at coinciding points.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical NNReal ENNReal

noncomputable section

/-- Exact Fock-space inner-product representation of `evalOrderedPair (wickSquareDist4D m) u v`. -/
theorem wickSquareDist4D_orderedPair_eq_fock {m : ℝ} (hm : 0 < m) (u v : OrderedOSWord) {R : ℕ}
    (hR : 2 * min u.1.length v.1.length + 1 ≤ R) :
    evalOrderedPair (wickSquareDist4D m) u v =
      ∑ r ∈ Finset.range R,
        ((((2 * Real.pi) ^ (3 * r) * (Nat.factorial r : ℝ) : ℝ) : ℂ)⁻¹) *
          ∫ p : Fin r → Fin 3 → ℝ,
            star (wickSquareWave m u r p) * wickSquareWave m v r p
            ∂(Measure.pi fun _ : Fin r => onShellMeasure m) := by
  let n₁ := u.1.length; let n₂ := v.1.length
  let f₁ : Fin n₁ → TestFn4D := fun i => thetaTestFn (u.1[n₁ - 1 - i.1]'(by omega)).1
  let f₂ : Fin n₂ → TestFn4D := fun j => (v.1[j.1]).1
  have hlen : (osWordReflect u.1 ++ v.1.map Subtype.val).length = n₁ + n₂ := by simp [osWordReflect, n₁, n₂]
  have hpt : ∀ i : Fin (osWordReflect u.1 ++ v.1.map Subtype.val).length,
      (osWordReflect u.1 ++ v.1.map Subtype.val)[i.1] = (Fin.append f₁ f₂) (i.cast hlen) := fun i => by
    by_cases hi : i.1 < n₁
    · have hlu : i.1 < (osWordReflect u.1).length := by simp [osWordReflect]; exact hi
      rw [List.getElem_append_left hlu, show i.cast hlen = Fin.castAdd n₂ ⟨i.1, hi⟩ from Fin.ext rfl, Fin.append_left]
      simp [osWordReflect, f₁, n₁]
    · have hge : (osWordReflect u.1).length ≤ i.1 := by simp [osWordReflect]; omega
      have hilt : i.1 < n₁ + n₂ := hlen ▸ i.2
      rw [List.getElem_append_right hge,
        show i.cast hlen = Fin.natAdd n₁ ⟨i.1 - n₁, by omega⟩ from Fin.ext (by simp; omega), Fin.append_right]
      have hlr : (osWordReflect u.1).length = n₁ := by simp [osWordReflect, n₁]
      simp [hlr, f₂]
  have hmem : prodSchwartz (Fin.append f₁ f₂) ∈ ZeroAtCoincidences (n₁ + n₂) :=
    prodSchwartz_mem_zeroAtCoincidences_of_len_eq hlen (orderedReflectAppend_mem_zeroAtCoincidences u v) hpt
  unfold evalOrderedPair
  rw [evalS0List_eq_of_len_eq (wickSquareDist4D m) hlen _ _ _ hmem hpt]
  unfold wickSquareDist4D; rw [_root_.sum_apply]
  change (∑ P : LoopFreePairing (n₁ + n₂),
      ∫ z : Fin (n₁ + n₂) → Momentum, prodSchwartz (Fin.append f₁ f₂) z * (wickSquareKernel m P z : ℂ)) = _
  rw [sum_loopFreePairing_eq_sum_partial]
  have hsub : Finset.range (2 * min n₁ n₂ + 1) ⊆ Finset.range R := Finset.range_mono hR
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hgl (D₁ : PartialLFDiagram n₁ r) (D₂ : PartialLFDiagram n₂ r) :
        (∫ z : Fin (n₁ + n₂) → Momentum, prodSchwartz (Fin.append f₁ f₂) z * (wickSquareKernel m (glueDiagrams D₁ D₂) z : ℂ)) =
          (((2 * Real.pi)⁻¹ ^ (3 * r) : ℝ) : ℂ) *
            ∫ p : Fin r → Fin 3 → ℝ,
              star (wickSquareWavePart m u (revPartialLFDiagram D₁) p) * wickSquareWavePart m v D₂ p
              ∂(Measure.pi fun _ : Fin r => onShellMeasure m) :=
      wickSquare_glue_integral_eq hm u v D₁ D₂
    simp_rw [hgl]
    have hsum_d1 : ∀ D₂ : PartialLFDiagram n₂ r,
        (∑ D₁ : PartialLFDiagram n₁ r,
          ∫ p : Fin r → Fin 3 → ℝ,
            star (wickSquareWavePart m u (revPartialLFDiagram D₁) p) * wickSquareWavePart m v D₂ p
            ∂(Measure.pi fun _ : Fin r => onShellMeasure m)) =
        ∑ D₁ : PartialLFDiagram n₁ r,
          ∫ p : Fin r → Fin 3 → ℝ,
            star (wickSquareWavePart m u D₁ p) * wickSquareWavePart m v D₂ p
            ∂(Measure.pi fun _ : Fin r => onShellMeasure m) := fun D₂ =>
      Fintype.sum_equiv revPartialLFDiagram _ _ fun _ => rfl
    have hswap_sum :
        (∑ D₁ : PartialLFDiagram n₁ r, ∑ D₂ : PartialLFDiagram n₂ r,
          (((2 * Real.pi)⁻¹ ^ (3 * r) : ℝ) : ℂ) *
            ∫ p : Fin r → Fin 3 → ℝ,
              star (wickSquareWavePart m u (revPartialLFDiagram D₁) p) * wickSquareWavePart m v D₂ p
              ∂(Measure.pi fun _ : Fin r => onShellMeasure m)) =
        (((2 * Real.pi)⁻¹ ^ (3 * r) : ℝ) : ℂ) *
          ∫ p : Fin r → Fin 3 → ℝ,
            star (wickSquareWave m u r p) * wickSquareWave m v r p
            ∂(Measure.pi fun _ : Fin r => onShellMeasure m) := by
      simp_rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; simp_rw [hsum_d1]; rw [Finset.sum_comm]
      have hint_dd (D₁ : PartialLFDiagram n₁ r) (D₂ : PartialLFDiagram n₂ r) :
          Integrable (fun p : Fin r → Fin 3 → ℝ =>
            star (wickSquareWavePart m u D₁ p) * wickSquareWavePart m v D₂ p)
            (Measure.pi fun _ : Fin r => onShellMeasure m) :=
        integrable_wickSquareWavePart_mul hm u v D₁ D₂
      have hrow (D₁ : PartialLFDiagram n₁ r) :
          (∑ D₂ : PartialLFDiagram n₂ r,
            ∫ p : Fin r → Fin 3 → ℝ,
              star (wickSquareWavePart m u D₁ p) * wickSquareWavePart m v D₂ p
              ∂(Measure.pi fun _ : Fin r => onShellMeasure m)) =
          ∫ p : Fin r → Fin 3 → ℝ,
            ∑ D₂ : PartialLFDiagram n₂ r,
              star (wickSquareWavePart m u D₁ p) * wickSquareWavePart m v D₂ p
            ∂(Measure.pi fun _ : Fin r => onShellMeasure m) :=
        (integral_finsetSum _ fun D₂ _ => hint_dd D₁ D₂).symm
      simp_rw [hrow]
      rw [← integral_finsetSum _ fun D₁ _ => integrable_finsetSum _ fun D₂ _ => hint_dd D₁ D₂]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only; unfold wickSquareWave; rw [star_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun D₁ _ => (Finset.mul_sum _ _ _).symm
    rw [hswap_sum, ← mul_assoc]
    congr 1
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_inv]
    congr 1; field_simp; rw [← mul_pow, one_div_mul_cancel (by positivity), one_pow]
  · intro r hr hnot
    have hgt : 2 * min n₁ n₂ < r := by
      simp only [Finset.mem_range, not_lt] at hr hnot; omega
    have hemp : IsEmpty (PartialLFDiagram n₁ r) ∨ IsEmpty (PartialLFDiagram n₂ r) := by
      rcases le_or_gt n₁ n₂ with hle | hlt
      · left; rw [min_eq_left hle] at hgt
        exact ⟨fun D => by
          have hc := Fintype.card_le_of_injective D.emb D.emb.injective
          rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc; omega⟩
      · right; rw [min_eq_right hlt.le] at hgt
        exact ⟨fun D => by
          have hc := Fintype.card_le_of_injective D.emb D.emb.injective
          rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc; omega⟩
    rcases hemp with _ | _
    · have h0 (p : Fin r → Fin 3 → ℝ) : wickSquareWave m u r p = 0 := by
        unfold wickSquareWave; exact Finset.sum_eq_zero fun D _ => IsEmpty.elim ‹_› D
      simp [h0]
    · have h0 (p : Fin r → Fin 3 → ℝ) : wickSquareWave m v r p = 0 := by
        unfold wickSquareWave; exact Finset.sum_eq_zero fun D _ => IsEmpty.elim ‹_› D
      simp [h0]

/-- **Strictly Time-Ordered Reflection Positivity `(E2)` for the 4D Wick Square `:φ²:`.** -/
theorem wickSquareDist4D_reflection_positive {m : ℝ} (hm : 0 < m)
    (N : ℕ) (w : Fin N → OrderedOSWord) (c : Fin N → ℂ) :
    let Q : ℂ := ∑ i : Fin N, ∑ j : Fin N,
      star (c i) * c j * evalOrderedPair (wickSquareDist4D m) (w i) (w j)
    Q.im = 0 ∧ 0 ≤ Q.re := by
  let R : ℕ := 2 * (Finset.univ.sup fun i : Fin N => (w i).1.length) + 1
  have hR (i j : Fin N) : 2 * min (w i).1.length (w j).1.length + 1 ≤ R := by
    have hle : (w i).1.length ≤ Finset.univ.sup fun k : Fin N => (w k).1.length :=
      Finset.le_sup (f := fun k : Fin N => (w k).1.length) (Finset.mem_univ i)
    have : min (w i).1.length (w j).1.length ≤ (w i).1.length := min_le_left _ _
    omega
  let μ (r : ℕ) : Measure (Fin r → Fin 3 → ℝ) := Measure.pi fun _ : Fin r => onShellMeasure m
  let Ψ (r : ℕ) (p : Fin r → Fin 3 → ℝ) : ℂ := ∑ i : Fin N, c i * wickSquareWave m (w i) r p
  let coef (r : ℕ) : ℝ := ((2 * Real.pi) ^ (3 * r) * (Nat.factorial r : ℝ))⁻¹
  have hcoef_nn (r : ℕ) : 0 ≤ coef r := by dsimp [coef]; positivity
  have hQ : (∑ i : Fin N, ∑ j : Fin N, star (c i) * c j * evalOrderedPair (wickSquareDist4D m) (w i) (w j)) =
      ∑ r ∈ Finset.range R, ((coef r : ℝ) : ℂ) * ∫ p : Fin r → Fin 3 → ℝ, star (Ψ r p) * Ψ r p ∂(μ r) := by
    have hrw (i j : Fin N) :
        star (c i) * c j * evalOrderedPair (wickSquareDist4D m) (w i) (w j) =
          ∑ r ∈ Finset.range R, ((coef r : ℝ) : ℂ) *
            ∫ p : Fin r → Fin 3 → ℝ,
              star (c i * wickSquareWave m (w i) r p) * (c j * wickSquareWave m (w j) r p) ∂(μ r) := by
      rw [wickSquareDist4D_orderedPair_eq_fock hm (w i) (w j) (hR i j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hterm : ∀ p, star (c i * wickSquareWave m (w i) r p) * (c j * wickSquareWave m (w j) r p) =
          (star (c i) * c j) * (star (wickSquareWave m (w i) r p) * wickSquareWave m (w j) r p) := fun p => by
        rw [star_mul']; ring
      simp_rw [hterm, integral_const_mul]
      dsimp only [coef]; rw [Complex.ofReal_inv]; ring
    simp_rw [hrw]
    let term (i j : Fin N) (r : ℕ) : ℂ := ((coef r : ℝ) : ℂ) *
      ∫ p : Fin r → Fin 3 → ℝ,
        star (c i * wickSquareWave m (w i) r p) * (c j * wickSquareWave m (w j) r p) ∂(μ r)
    change (∑ i : Fin N, ∑ j : Fin N, ∑ r ∈ Finset.range R, term i j r) = _
    have hswap : (∑ i : Fin N, ∑ j : Fin N, ∑ r ∈ Finset.range R, term i j r) =
        ∑ r ∈ Finset.range R, ∑ i : Fin N, ∑ j : Fin N, term i j r := by
      trans (∑ i : Fin N, ∑ r ∈ Finset.range R, ∑ j : Fin N, term i j r)
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [term]
    have hpull_i (i : Fin N) :
        (∑ j : Fin N, ((coef r : ℝ) : ℂ) *
          ∫ p : Fin r → Fin 3 → ℝ,
            star (c i * wickSquareWave m (w i) r p) * (c j * wickSquareWave m (w j) r p) ∂(μ r)) =
        ((coef r : ℝ) : ℂ) * ∑ j : Fin N,
          ∫ p : Fin r → Fin 3 → ℝ,
            star (c i * wickSquareWave m (w i) r p) * (c j * wickSquareWave m (w j) r p) ∂(μ r) :=
      (Finset.mul_sum _ _ _).symm
    simp_rw [hpull_i]; rw [← Finset.mul_sum]; congr 1
    have hint_ij (i j : Fin N) :
        Integrable (fun p : Fin r → Fin 3 → ℝ =>
          star (c i * wickSquareWave m (w i) r p) * (c j * wickSquareWave m (w j) r p)) (μ r) := by
      have hrew : (fun p : Fin r → Fin 3 → ℝ =>
          star (c i * wickSquareWave m (w i) r p) * (c j * wickSquareWave m (w j) r p)) =
          fun p => ∑ D₁ : PartialLFDiagram (w i).1.length r, ∑ D₂ : PartialLFDiagram (w j).1.length r,
            (star (c i) * c j) * (star (wickSquareWavePart m (w i) D₁ p) * wickSquareWavePart m (w j) D₂ p) :=
        funext fun p => by
          unfold wickSquareWave
          rw [star_mul', star_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun D₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun D₂ _ => by ring
      rw [hrew]
      exact integrable_finsetSum _ fun D₁ _ => integrable_finsetSum _ fun D₂ _ =>
        (integrable_wickSquareWavePart_mul hm (w i) (w j) D₁ D₂).const_mul _
    have hrow (i : Fin N) :
        (∑ j : Fin N, ∫ p : Fin r → Fin 3 → ℝ,
          star (c i * wickSquareWave m (w i) r p) * (c j * wickSquareWave m (w j) r p) ∂(μ r)) =
        ∫ p : Fin r → Fin 3 → ℝ,
          ∑ j : Fin N, star (c i * wickSquareWave m (w i) r p) * (c j * wickSquareWave m (w j) r p) ∂(μ r) :=
      (integral_finsetSum _ fun j _ => hint_ij i j).symm
    simp_rw [hrow]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [Ψ]; rw [star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  dsimp only; rw [hQ]
  have hterm_re (r : ℕ) :
      (((coef r : ℝ) : ℂ) * ∫ p : Fin r → Fin 3 → ℝ, star (Ψ r p) * Ψ r p ∂(μ r)).im = 0 ∧
      0 ≤ (((coef r : ℝ) : ℂ) * ∫ p : Fin r → Fin 3 → ℝ, star (Ψ r p) * Ψ r p ∂(μ r)).re := by
    have hreal (p : Fin r → Fin 3 → ℝ) : star (Ψ r p) * Ψ r p = ((‖Ψ r p‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [hreal]
    have hcoe : (∫ p : Fin r → Fin 3 → ℝ, ((‖Ψ r p‖ ^ 2 : ℝ) : ℂ) ∂(μ r)) =
        ((∫ p : Fin r → Fin 3 → ℝ, ‖Ψ r p‖ ^ 2 ∂(μ r) : ℝ) : ℂ) := integral_ofReal
    rw [hcoe, ← Complex.ofReal_mul, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, mul_nonneg (hcoef_nn r) (integral_nonneg fun _ => sq_nonneg _)⟩
  constructor
  · rw [Complex.im_sum]; exact Finset.sum_eq_zero fun r _ => (hterm_re r).1
  · rw [Complex.re_sum]; exact Finset.sum_nonneg fun r _ => (hterm_re r).2

/-- **Exact 1975 Osterwalder–Schrader System for the 4D Massive Wick Square `:φ²:`:**
Constructed directly on the coincidence-free test space `𝒮₀(ℝ^{4n})` with strictly time-ordered
reflection positivity `(E2)` and linear growth `(E0')` of total Schwartz order `≤ 8 · n`.

Because its 2-point function `2 · G_m(z)² ~ |z|⁻⁴` is not locally integrable near `0`
(`not_integrableOn_wickSquare_twoPt`), this system exhibits a concrete composite free-field witness
accepted directly by the 1975 axioms on `𝒮₀(ℝ^{4n})` with no subtraction at coinciding points. -/
def wickSquareSystem1975 {m : ℝ} (hm : 0 < m) : OS1975SchwingerSystem4D where
  S := wickSquareDist4D m
  norm_zero := wickSquareDist4D_norm_zero m
  linear_growth := wickSquareDist4D_linear_growth m
  trans_inv := wickSquareDist4D_trans_inv m
  so4_inv := wickSquareDist4D_so4_inv m
  reflection_positive := wickSquareDist4D_reflection_positive hm
  perm_inv := wickSquareDist4D_perm_inv m

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
