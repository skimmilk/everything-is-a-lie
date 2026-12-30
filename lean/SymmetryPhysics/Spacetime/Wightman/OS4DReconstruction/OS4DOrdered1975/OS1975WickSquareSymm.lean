/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975WickSquareDist

/-!
# Euclidean Symmetries and Exact 2-Point Kernel of the 4D Wick Square `:φ²:`

Proves axioms `(E1)` (Euclidean translation and `SO(4)` invariance) and `(E3)` (full
permutation symmetry) for the 4D massive Wick-square Schwinger distributions
`wickSquareDist4D m n : S0Config n →L[ℂ] ℂ`, together with the exact 2-point kernel identity:

`wickSquareDist4D m 2 Φ = ∫ x, Φ(x₀, x₁) · 2 (heatKernelProp4D m (x₀ - x₁))² dx`.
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

lemma wickSquareDist4D_trans_inv (m : ℝ) (n : ℕ) (a : Momentum) (Φ : S0Config n) :
    wickSquareDist4D m n (transS0Config n a Φ) = wickSquareDist4D m n Φ := by
  unfold wickSquareDist4D; simp only [_root_.sum_apply]
  refine Finset.sum_congr rfl fun P _ => ?_
  change (∫ x : Fin n → Momentum, Φ.1 (fun k => x k - a) * (wickSquareKernel m P x : ℂ)) =
    ∫ x : Fin n → Momentum, Φ.1 x * (wickSquareKernel m P x : ℂ)
  have hker (x : Fin n → Momentum) : wickSquareKernel m P x = wickSquareKernel m P (x - fun _ => a) :=
    Finset.prod_congr rfl fun e _ => by congr 1; simp [Pi.sub_apply]
  have hrew : (∫ x : Fin n → Momentum, Φ.1 (fun k => x k - a) * (wickSquareKernel m P x : ℂ)) =
      ∫ x : Fin n → Momentum, Φ.1 (x - fun _ => a) * (wickSquareKernel m P (x - fun _ => a) : ℂ) :=
    integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [hker x]; rfl)
  rw [hrew]
  exact MeasureTheory.integral_sub_right_eq_self
    (fun x : Fin n → Momentum => Φ.1 x * (wickSquareKernel m P x : ℂ)) (fun _ => a)

lemma wickSquareDist4D_so4_inv (m : ℝ) (n : ℕ) (R : SO4) (Φ : S0Config n) :
    wickSquareDist4D m n (so4S0Config n R Φ) = wickSquareDist4D m n Φ := by
  unfold wickSquareDist4D; simp only [_root_.sum_apply]
  refine Finset.sum_congr rfl fun P _ => ?_
  change (∫ x : Fin n → Momentum, Φ.1 (fun k => R.1ᵀ *ᵥ x k) * (wickSquareKernel m P x : ℂ)) =
    ∫ x : Fin n → Momentum, Φ.1 x * (wickSquareKernel m P x : ℂ)
  have hker (x : Fin n → Momentum) : wickSquareKernel m P x = wickSquareKernel m P (fun k => R.1ᵀ *ᵥ x k) :=
    Finset.prod_congr rfl fun e _ => by
      rw [← Matrix.mulVec_sub, heatKernelProp4D_so4]
  have hrew : (∫ x : Fin n → Momentum, Φ.1 (fun k => R.1ᵀ *ᵥ x k) * (wickSquareKernel m P x : ℂ)) =
      ∫ x : Fin n → Momentum, Φ.1 (fun k => (so4CLE R).symm (x k)) *
        (wickSquareKernel m P (fun k => (so4CLE R).symm (x k)) : ℂ) :=
    integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [hker x]; rfl)
  rw [hrew]
  have hmp1 : MeasurePreserving (so4CLE R).symm volume volume := by
    have hdet : LinearMap.det ((so4CLE R).toLinearEquiv.toLinearMap : Momentum →ₗ[ℝ] Momentum) = 1 := by
      have hmat : ((so4CLE R).toLinearEquiv.toLinearMap : Momentum →ₗ[ℝ] Momentum) = Matrix.toLin' R.1 := rfl
      rw [hmat, LinearMap.det_toLin']; exact R.2.2
    refine ⟨(so4CLE R).symm.continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (so4CLE R).symm.continuous.measurable hs]
    change volume ((so4CLE R).symm.toLinearEquiv ⁻¹' s) = volume s
    have hsym : ((so4CLE R).symm.toLinearEquiv).symm.toLinearMap = (so4CLE R).toLinearEquiv.toLinearMap := rfl
    rw [Measure.addHaar_preimage_linearEquiv, hsym, hdet, abs_one, ENNReal.ofReal_one, one_mul]
  have hmp : MeasurePreserving (fun x : Fin n → Momentum => fun k => (so4CLE R).symm (x k)) volume volume := by
    rw [volume_pi]; exact MeasureTheory.measurePreserving_pi _ _ fun _ => hmp1
  exact hmp.integral_comp
    (ContinuousLinearEquiv.toHomeomorph (ContinuousLinearEquiv.piCongrRight fun _ : Fin n => (so4CLE R).symm)).measurableEmbedding
    (fun x => Φ.1 x * (wickSquareKernel m P x : ℂ))

lemma wickSquareDist4D_perm_inv (m : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n)) (Φ : S0Config n) :
    wickSquareDist4D m n (permS0Config n σ Φ) = wickSquareDist4D m n Φ := by
  unfold wickSquareDist4D; simp only [_root_.sum_apply]
  refine Fintype.sum_equiv (conjLoopFreePairing σ) _ _ fun P => ?_
  change (∫ x : Fin n → Momentum, Φ.1 (fun k => x (σ k)) * (wickSquareKernel m P x : ℂ)) =
    ∫ y : Fin n → Momentum, Φ.1 y * (wickSquareKernel m (conjLoopFreePairing σ P) y : ℂ)
  let π : (Fin n → Momentum) ≃ᵐ (Fin n → Momentum) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n => Momentum) σ.symm
  have hmp : MeasurePreserving π volume volume := by
    rw [volume_pi]; exact MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure Momentum)) σ.symm
  conv_rhs => rw [← hmp.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hπ (k : Fin n) : π x k = x (σ k) := by
    change Equiv.piCongrLeft (fun _ : Fin n => Momentum) σ.symm x k = _
    rw [Equiv.piCongrLeft_apply_eq_cast]; simp
  have hπ_eq : π x = fun k => x (σ k) := funext hπ
  dsimp only; rw [hπ_eq]; congr 1; congr 1
  let τ : Equiv.Perm (Fin n × Fin 2) := σ.prodCongr (Equiv.refl (Fin 2))
  let eMap : Fin n × Fin 2 → Fin n × Fin 2 := fun e =>
    if (τ e).1 < (P.1 (τ e)).1 then τ e else P.1 (τ e)
  refine (Finset.prod_bij (fun e _ => eMap e) (fun e he => ?_) (fun e₁ he₁ e₂ he₂ h => ?_) (fun f hf => ?_)
      (fun e he => ?_)).symm
  · dsimp only [eMap]; split_ifs with hlt
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [P.2.1 (τ e)]; exact (lt_or_gt_of_ne (P.2.2 (τ e)).symm).resolve_left hlt
  · have hcases (e : Fin n × Fin 2) : eMap e = τ e ∨ eMap e = P.1 (τ e) := by
      dsimp only [eMap]; split_ifs; exact Or.inl rfl; exact Or.inr rfl
    have h1 := (Finset.mem_filter.mp he₁).2
    have h2 := (Finset.mem_filter.mp he₂).2
    rcases hcases e₁ with hc1 | hc1 <;> rcases hcases e₂ with hc2 | hc2
    · rw [hc1, hc2] at h; exact τ.injective h
    · exfalso; rw [hc1, hc2] at h
      have hpe : (conjLoopFreePairing σ P).1 e₂ = e₁ := by
        change τ.symm (P.1 (τ e₂)) = e₁; exact (Equiv.symm_apply_eq τ).mpr h.symm
      have hpe' : (conjLoopFreePairing σ P).1 e₁ = e₂ := by
        rw [← hpe, (conjLoopFreePairing σ P).2.1]
      rw [hpe] at h2; rw [hpe'] at h1; exact lt_asymm h1 h2
    · exfalso; rw [hc1, hc2] at h
      have hpe : (conjLoopFreePairing σ P).1 e₁ = e₂ := by
        change τ.symm (P.1 (τ e₁)) = e₂; exact (Equiv.symm_apply_eq τ).mpr h
      have hpe' : (conjLoopFreePairing σ P).1 e₂ = e₁ := by
        rw [← hpe, (conjLoopFreePairing σ P).2.1]
      rw [hpe] at h1; rw [hpe'] at h2; exact lt_asymm h1 h2
    · rw [hc1, hc2] at h; exact τ.injective (P.1.injective h)
  · have hf_lt : f.1 < (P.1 f).1 := (Finset.mem_filter.mp hf).2
    by_cases h : (τ.symm f).1 < ((conjLoopFreePairing σ P).1 (τ.symm f)).1
    · refine ⟨τ.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
      dsimp only [eMap]; rw [Equiv.apply_symm_apply, if_pos hf_lt]
    · refine ⟨τ.symm (P.1 f), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hrev : (conjLoopFreePairing σ P).1 (τ.symm (P.1 f)) = τ.symm f := by
          change τ.symm (P.1 (τ (τ.symm (P.1 f)))) = τ.symm f; rw [Equiv.apply_symm_apply, P.2.1]
        rw [hrev]
        have hne : (τ.symm (P.1 f)).1 ≠ (τ.symm f).1 := by
          intro heq; apply P.2.2 f
          have h1 : σ (τ.symm (P.1 f)).1 = σ (τ.symm f).1 := congrArg σ heq
          simpa [τ] using h1
        have hpe2 : (conjLoopFreePairing σ P).1 (τ.symm f) = τ.symm (P.1 f) := by
          change τ.symm (P.1 (τ (τ.symm f))) = _; rw [Equiv.apply_symm_apply]
        rw [hpe2] at h
        exact (lt_or_gt_of_ne hne).resolve_right h
      · dsimp only [eMap]; rw [Equiv.apply_symm_apply, P.2.1, if_neg (not_lt.mpr hf_lt.le)]
  · dsimp only [eMap]; split_ifs with hlt
    · have h1 : (τ e).1 = σ e.1 := rfl
      have h2 : (P.1 (τ e)).1 = σ ((conjLoopFreePairing σ P).1 e).1 := by
        change (P.1 (τ e)).1 = σ (τ.symm (P.1 (τ e))).1; simp [τ]
      rw [h1, h2]
    · have h1 : (P.1 (τ e)).1 = σ ((conjLoopFreePairing σ P).1 e).1 := by
        change (P.1 (τ e)).1 = σ (τ.symm (P.1 (τ e))).1; simp [τ]
      have h2 : (P.1 (P.1 (τ e))).1 = σ e.1 := by rw [P.2.1]; rfl
      rw [h1, h2, ← neg_sub, heatKernelProp4D_neg]

/-- Exact 2-point kernel identity for `:φ²:`:
`wickSquareDist4D m 2 Φ = ∫ x, Φ(x₀, x₁) · 2 (heatKernelProp4D m (x₀ - x₁))² dx`. -/
theorem wickSquareDist4D_two (m : ℝ) (Φ : S0Config 2) :
    wickSquareDist4D m 2 Φ =
      ∫ x : Fin 2 → Momentum, Φ.1 x * ((2 * (heatKernelProp4D m (x 0 - x 1)) ^ 2 : ℝ) : ℂ) := by
  let P₁ : LoopFreePairing 2 :=
    ⟨Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin 2)),
     fun ⟨i, a⟩ => by fin_cases i <;> fin_cases a <;> decide,
     fun ⟨i, a⟩ => by fin_cases i <;> fin_cases a <;> decide⟩
  let P₂ : LoopFreePairing 2 :=
    ⟨Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1),
     fun ⟨i, a⟩ => by fin_cases i <;> fin_cases a <;> decide,
     fun ⟨i, a⟩ => by fin_cases i <;> fin_cases a <;> decide⟩
  have hne12 : P₁ ≠ P₂ := fun h => by
    have := congrArg (fun P : LoopFreePairing 2 => P.1 (0, 0)) h
    simp [P₁, P₂] at this
  have huniv : (Finset.univ : Finset (LoopFreePairing 2)) = {P₁, P₂} := by
    have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    ext P; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h00_1 : (P.1 (0, 0)).1 = 1 := by
      have hne : (P.1 (0, 0)).1 ≠ 0 := P.2.2 (0, 0)
      rcases hfin2 (P.1 (0, 0)).1 with h | h
      · exact absurd h hne
      · exact h
    have h01_1 : (P.1 (0, 1)).1 = 1 := by
      have hne : (P.1 (0, 1)).1 ≠ 0 := P.2.2 (0, 1)
      rcases hfin2 (P.1 (0, 1)).1 with h | h
      · exact absurd h hne
      · exact h
    have h00_ne_01 : (P.1 (0, 0)).2 ≠ (P.1 (0, 1)).2 := fun heq => by
      have h := P.1.injective (Prod.ext (h00_1.trans h01_1.symm) heq)
      simp at h
    rcases hfin2 (P.1 (0, 0)).2 with ha | ha
    · left
      have hp00 : P.1 (0, 0) = (1, 0) := Prod.ext h00_1 ha
      have hp01 : P.1 (0, 1) = (1, 1) := Prod.ext h01_1 (by
        rcases hfin2 (P.1 (0, 1)).2 with hb | hb
        · exact absurd (ha.trans hb.symm) h00_ne_01
        · exact hb)
      have hp10 : P.1 (1, 0) = (0, 0) := by rw [← hp00, P.2.1]
      have hp11 : P.1 (1, 1) = (0, 1) := by rw [← hp01, P.2.1]
      exact Subtype.ext (Equiv.ext fun ⟨i, a⟩ => by
        fin_cases i <;> fin_cases a <;> simp [P₁, hp00, hp01, hp10, hp11])
    · right
      have hp00 : P.1 (0, 0) = (1, 1) := Prod.ext h00_1 ha
      have hp01 : P.1 (0, 1) = (1, 0) := Prod.ext h01_1 (by
        rcases hfin2 (P.1 (0, 1)).2 with hb | hb
        · exact hb
        · exact absurd (ha.trans hb.symm) h00_ne_01)
      have hp11 : P.1 (1, 1) = (0, 0) := by rw [← hp00, P.2.1]
      have hp10 : P.1 (1, 0) = (0, 1) := by rw [← hp01, P.2.1]
      exact Subtype.ext (Equiv.ext fun ⟨i, a⟩ => by
        fin_cases i <;> fin_cases a <;> simp [P₂, hp00, hp01, hp10, hp11])
  have hker_eq (P : LoopFreePairing 2) (hP : P = P₁ ∨ P = P₂) (x : Fin 2 → Momentum) :
      wickSquareKernel m P x = (heatKernelProp4D m (x 0 - x 1)) ^ 2 := by
    rcases hP with rfl | rfl
    · unfold wickSquareKernel
      have hset : lfPairsOf P₁ = {((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))} := by
        ext ⟨i, a⟩; fin_cases i <;> fin_cases a <;> simp [lfPairsOf, P₁]
      rw [hset, Finset.prod_pair (by decide)]; simp [P₁, sq]
    · unfold wickSquareKernel
      have hset : lfPairsOf P₂ = {((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))} := by
        ext ⟨i, a⟩; fin_cases i <;> fin_cases a <;> simp [lfPairsOf, P₂]
      rw [hset, Finset.prod_pair (by decide)]; simp [P₂, sq]
  unfold wickSquareDist4D
  rw [_root_.sum_apply, huniv, Finset.sum_pair hne12]
  change (∫ x, Φ.1 x * (wickSquareKernel m P₁ x : ℂ)) + (∫ x, Φ.1 x * (wickSquareKernel m P₂ x : ℂ)) = _
  rw [← integral_add (integrable_wickSquare_pairing m P₁ Φ) (integrable_wickSquare_pairing m P₂ Φ)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [hker_eq P₁ (Or.inl rfl), hker_eq P₂ (Or.inr rfl)]
  push_cast; ring

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
