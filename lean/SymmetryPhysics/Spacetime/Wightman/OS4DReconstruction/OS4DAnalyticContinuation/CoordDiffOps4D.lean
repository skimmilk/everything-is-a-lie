/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.TimeLaplaceDensity4D

/-!
# Time-Space Splitting and Coordinate Differential Operators on `SchwartzConfig m`

Constructs the measure-preserving time-space splitting `splitTimeSpace4D` / `joinTimeSpace4D`,
the continuous linear differential operators `coordDerivCLM`, `timeDiffOp4D`, and
`spatialLaplOp4D` on `SchwartzConfig m`, their action on open-zero and exponential functions,
and the coordinate-wise decay bound `norm_schwartzConfig_coord_decay`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open SymmetryPhysics.QFT2D.Phi42D
open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical

noncomputable section

/-! ### Time-Space Coordinate Splitting and Measure Preservation -/

/-- Continuous linear equivalence splitting `(Fin m → Momentum)` into time coordinates
`Fin m → ℝ` and spatial coordinates `Fin m → Fin 3 → ℝ`. -/
def splitTimeSpace4D (m : ℕ) :
    (Fin m → Momentum) ≃L[ℝ] (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (fun j => p j 0, fun j a => p j a.succ)
      invFun := fun q j => Fin.cons (q.1 j) (q.2 j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => by
        funext j μ; refine Fin.cases rfl (fun _ => rfl) μ
      right_inv := fun ⟨E_vec, p_sp⟩ => Prod.ext rfl rfl }

/-- Inverse of `splitTimeSpace4D m`, joining `(E_vec, p_sp)` into `Fin m → Momentum`. -/
abbrev joinTimeSpace4D (m : ℕ) (E_vec : Fin m → ℝ) (p_sp : Fin m → Fin 3 → ℝ) :
    Fin m → Momentum :=
  (splitTimeSpace4D m).symm (E_vec, p_sp)

lemma joinTimeSpace4D_apply_zero {m : ℕ} (E_vec : Fin m → ℝ) (p_sp : Fin m → Fin 3 → ℝ) (j : Fin m) :
    joinTimeSpace4D m E_vec p_sp j 0 = E_vec j := rfl

lemma joinTimeSpace4D_apply_succ {m : ℕ} (E_vec : Fin m → ℝ) (p_sp : Fin m → Fin 3 → ℝ)
    (j : Fin m) (a : Fin 3) :
    joinTimeSpace4D m E_vec p_sp j a.succ = p_sp j a := rfl

lemma measurePreserving_splitTimeSpace4D :
    ∀ m : ℕ, MeasurePreserving (splitTimeSpace4D m)
      (volume : Measure (Fin m → Momentum))
      ((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ)))
  | 0 => by
    have hmeas : Measurable (splitTimeSpace4D 0) := (splitTimeSpace4D 0).continuous.measurable
    refine ⟨hmeas, ?_⟩
    symm; refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.map_apply hmeas (hs.prod ht)]
    have hvol0 : ∀ (α : Type) [MeasureSpace α] [SigmaFinite (volume : Measure α)],
        (volume : Measure (Fin 0 → α)) Set.univ = 1 := fun α _ _ => by
      rw [show (volume : Measure (Fin 0 → α)) = Measure.pi (fun _ : Fin 0 => volume) from volume_pi,
        Measure.pi_univ]; simp
    by_cases h1 : Fin.elim0 ∈ s
    · by_cases h2 : Fin.elim0 ∈ t
      · have hs_eq : s = Set.univ := Set.eq_univ_of_forall fun x => by rwa [Subsingleton.elim x Fin.elim0]
        have ht_eq : t = Set.univ := Set.eq_univ_of_forall fun x => by rwa [Subsingleton.elim x Fin.elim0]
        rw [hs_eq, ht_eq, Set.univ_prod_univ, Set.preimage_univ,
          hvol0 Momentum, hvol0 ℝ, hvol0 (Fin 3 → ℝ), mul_one]
      · have ht_eq : t = ∅ := Set.eq_empty_of_forall_notMem fun x hx => h2 (by rwa [Subsingleton.elim x Fin.elim0] at hx)
        rw [ht_eq, Set.prod_empty, Set.preimage_empty, measure_empty, measure_empty, mul_zero]
    · have hs_eq : s = ∅ := Set.eq_empty_of_forall_notMem fun x hx => h1 (by rwa [Subsingleton.elim x Fin.elim0] at hx)
      rw [hs_eq, Set.empty_prod, Set.preimage_empty, measure_empty, measure_empty, zero_mul]
  | m + 1 => by
    have hmeas : Measurable (splitTimeSpace4D (m + 1)) := (splitTimeSpace4D (m + 1)).continuous.measurable
    refine ⟨hmeas, ?_⟩
    let splitHead : (Fin (m + 1) → Momentum) ≃ᵐ Momentum × (Fin m → Momentum) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Momentum) 0
    have hmp_head : MeasurePreserving splitHead
        (volume : Measure (Fin (m + 1) → Momentum))
        ((volume : Measure Momentum).prod (volume : Measure (Fin m → Momentum))) := by
      rw [volume_pi, volume_pi]
      exact MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure Momentum)) 0
    let splitMom : Momentum ≃ᵐ ℝ × (Fin 3 → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
    have hmp_mom : MeasurePreserving splitMom
        (volume : Measure Momentum)
        ((volume : Measure ℝ).prod (volume : Measure (Fin 3 → ℝ))) := by
      rw [volume_pi, volume_pi]
      exact MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 4 => (volume : Measure ℝ)) 0
    let mp_mid := (hmp_mom.prod (measurePreserving_splitTimeSpace4D m)).comp hmp_head
    let r1 : (ℝ × (Fin 3 → ℝ)) × ((Fin m → ℝ) × (Fin m → Fin 3 → ℝ)) ≃ᵐ
        ℝ × ((Fin 3 → ℝ) × ((Fin m → ℝ) × (Fin m → Fin 3 → ℝ))) := MeasurableEquiv.prodAssoc
    let r2 : ℝ × ((Fin 3 → ℝ) × ((Fin m → ℝ) × (Fin m → Fin 3 → ℝ))) ≃ᵐ
        ℝ × (((Fin 3 → ℝ) × (Fin m → ℝ)) × (Fin m → Fin 3 → ℝ)) :=
      (MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodAssoc.symm
    let r3 : ℝ × (((Fin 3 → ℝ) × (Fin m → ℝ)) × (Fin m → Fin 3 → ℝ)) ≃ᵐ
        ℝ × (((Fin m → ℝ) × (Fin 3 → ℝ)) × (Fin m → Fin 3 → ℝ)) :=
      (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _))
    let r4 : ℝ × (((Fin m → ℝ) × (Fin 3 → ℝ)) × (Fin m → Fin 3 → ℝ)) ≃ᵐ
        ℝ × ((Fin m → ℝ) × ((Fin 3 → ℝ) × (Fin m → Fin 3 → ℝ))) :=
      (MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodAssoc
    let r5 : ℝ × ((Fin m → ℝ) × ((Fin 3 → ℝ) × (Fin m → Fin 3 → ℝ))) ≃ᵐ
        (ℝ × (Fin m → ℝ)) × ((Fin 3 → ℝ) × (Fin m → Fin 3 → ℝ)) := MeasurableEquiv.prodAssoc.symm
    let reshuffle := r1.trans (r2.trans (r3.trans (r4.trans r5)))
    have hmp_resh : MeasurePreserving reshuffle
        (((volume : Measure ℝ).prod (volume : Measure (Fin 3 → ℝ))).prod
          ((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ))))
        (((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))).prod
          ((volume : Measure (Fin 3 → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ)))) :=
      (measurePreserving_prodAssoc _ _ _).symm.comp
        (((MeasurePreserving.id _).prod (measurePreserving_prodAssoc _ _ _)).comp
          (((MeasurePreserving.id _).prod (Measure.measurePreserving_swap.prod (MeasurePreserving.id _))).comp
            (((MeasurePreserving.id _).prod (measurePreserving_prodAssoc _ _ _).symm).comp
              (measurePreserving_prodAssoc _ _ _))))
    let consTime : (ℝ × (Fin m → ℝ)) ≃ᵐ (Fin (m + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    let consSpace : ((Fin 3 → ℝ) × (Fin m → Fin 3 → ℝ)) ≃ᵐ (Fin (m + 1) → Fin 3 → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin 3 → ℝ) 0).symm
    have hmp_cons : MeasurePreserving (consTime.prodCongr consSpace)
        (((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))).prod
          ((volume : Measure (Fin 3 → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ))))
        ((volume : Measure (Fin (m + 1) → ℝ)).prod (volume : Measure (Fin (m + 1) → Fin 3 → ℝ))) := by
      have h1 : MeasurePreserving consTime ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))
          (volume : Measure (Fin (m + 1) → ℝ)) := by
        rw [volume_pi, volume_pi]
        exact (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0).symm
      have h2 : MeasurePreserving consSpace ((volume : Measure (Fin 3 → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ)))
          (volume : Measure (Fin (m + 1) → Fin 3 → ℝ)) := by
        rw [volume_pi, volume_pi]
        exact (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure (Fin 3 → ℝ))) 0).symm
      exact h1.prod h2
    have hcomp : (splitTimeSpace4D (m + 1) : (Fin (m + 1) → Momentum) → _) =
        (consTime.prodCongr consSpace) ∘ reshuffle ∘ (Prod.map splitMom (splitTimeSpace4D m)) ∘ splitHead := by
      funext p
      refine Prod.ext (funext fun j => Fin.cases rfl (fun _ => rfl) j)
        (funext fun j => Fin.cases rfl (fun _ => rfl) j)
    have htot := hmp_cons.comp (hmp_resh.comp mp_mid)
    rw [← hcomp] at htot
    exact htot.map_eq

/-! ### Continuous Linear Partial-Derivative Operators on `SchwartzConfig m` -/

/-- Standard basis vector `e_{j, μ}` in `Fin m → Momentum`. -/
def basisVec4D (m : ℕ) (j : Fin m) (μ : Fin 4) : Fin m → Momentum :=
  Pi.single j (Pi.single μ (1 : ℝ))

/-- Continuous linear partial derivative `∂_{p_j^μ}` on `SchwartzConfig m`. -/
def coordDerivCLM (m : ℕ) (j : Fin m) (μ : Fin 4) :
    SchwartzConfig m →L[ℂ] SchwartzConfig m :=
  LineDeriv.lineDerivOpCLM ℂ (SchwartzConfig m) (basisVec4D m j μ)

lemma coordDerivCLM_apply {m : ℕ} (j : Fin m) (μ : Fin 4) (φ : SchwartzConfig m)
    (p : Fin m → Momentum) :
    coordDerivCLM m j μ φ p = fderiv ℝ (⇑φ) p (basisVec4D m j μ) := by
  change LineDeriv.lineDerivOp (basisVec4D m j μ) φ p = _
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]

lemma hasDerivAt_slice_coordDerivCLM {m : ℕ} (j : Fin m) (μ : Fin 4) (φ : SchwartzConfig m)
    (p : Fin m → Momentum) :
    HasDerivAt (fun t : ℝ => φ (p + t • basisVec4D m j μ)) (coordDerivCLM m j μ φ p) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => p + t • basisVec4D m j μ) (basisVec4D m j μ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (basisVec4D m j μ) |>.const_add p
  have h2 : HasFDerivAt (⇑φ) (fderiv ℝ (⇑φ) p) (p + (0 : ℝ) • basisVec4D m j μ) := by
    simpa using ((φ.smooth ⊤).differentiable (by simp) p).hasFDerivAt
  rw [coordDerivCLM_apply]
  exact h2.comp_hasDerivAt 0 h1

lemma coordDerivCLM_eq_zero_of_eventually_zero {m : ℕ} (j : Fin m) (μ : Fin 4)
    {φ : SchwartzConfig m} {p : Fin m → Momentum}
    (h : (⇑φ : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 p] fun _ => (0 : ℂ)) :
    coordDerivCLM m j μ φ p = 0 := by
  rw [coordDerivCLM_apply, h.fderiv_eq, fderiv_const_apply]; simp

/-- Iterated composition `T^k : E →L[ℂ] E` on any topological `ℂ`-vector space. -/
def iterCLM {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] :
    ℕ → (E →L[ℂ] E) → (E →L[ℂ] E)
  | 0, _ => ContinuousLinearMap.id ℂ E
  | k + 1, T => T.comp (iterCLM k T)

lemma iterCLM_succ_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (k : ℕ) (T : E →L[ℂ] E) (x : E) :
    iterCLM (k + 1) T x = T (iterCLM k T x) := rfl

/-- Single-coordinate time differential operator `1 - ∂_{p_j⁰}` on `SchwartzConfig m`. -/
def oneSubTimeDerivCLM (m : ℕ) (j : Fin m) : SchwartzConfig m →L[ℂ] SchwartzConfig m :=
  ContinuousLinearMap.id ℂ (SchwartzConfig m) - coordDerivCLM m j 0

/-- Joint time differential operator `∏_{j=0}^{m-1} (1 - ∂_{p_j⁰})^{P + 2}` on `SchwartzConfig m`. -/
def timeDiffOp4D (m : ℕ) (P : ℕ) : SchwartzConfig m →L[ℂ] SchwartzConfig m :=
  (List.finRange m).foldl
    (fun acc j => (iterCLM (P + 2) (oneSubTimeDerivCLM m j)).comp acc)
    (ContinuousLinearMap.id ℂ (SchwartzConfig m))

/-- Single-coordinate spatial Helmholtz operator `1 - ∂_{p_j^{a+1}}^2` on `SchwartzConfig m`. -/
def spatialLapl1CLM (m : ℕ) (j : Fin m) (a : Fin 3) : SchwartzConfig m →L[ℂ] SchwartzConfig m :=
  ContinuousLinearMap.id ℂ (SchwartzConfig m) -
    (coordDerivCLM m j a.succ).comp (coordDerivCLM m j a.succ)

/-- Joint spatial Helmholtz power `∏_{j, a} (1 - ∂_{p_j^{a+1}}^2)^K` on `SchwartzConfig m`. -/
def spatialLaplOp4D (m : ℕ) (K : ℕ) : SchwartzConfig m →L[ℂ] SchwartzConfig m :=
  (List.finRange m).foldl
    (fun acc j => (List.finRange 3).foldl
      (fun acc' a => (iterCLM K (spatialLapl1CLM m j a)).comp acc') acc)
    (ContinuousLinearMap.id ℂ (SchwartzConfig m))

lemma foldl_preserves_open_zero {m : ℕ} {U : Set (Fin m → Momentum)}
    {ι : Type*} (L : List ι) (F : ι → SchwartzConfig m →L[ℂ] SchwartzConfig m)
    (hF : ∀ i (ψ : SchwartzConfig m), (∀ p ∈ U, ψ p = 0) → ∀ p ∈ U, F i ψ p = 0)
    (acc : SchwartzConfig m →L[ℂ] SchwartzConfig m)
    (hacc : ∀ (ψ : SchwartzConfig m), (∀ p ∈ U, ψ p = 0) → ∀ p ∈ U, acc ψ p = 0)
    (ψ : SchwartzConfig m) (hψ : ∀ p ∈ U, ψ p = 0) :
    ∀ p ∈ U, (L.foldl (fun a i => (F i).comp a) acc) ψ p = 0 := by
  induction L generalizing acc with
  | nil => exact hacc ψ hψ
  | cons i rest ih =>
    exact ih ((F i).comp acc) (fun φ hφ => hF i (acc φ) (hacc φ hφ))

lemma timeDiffOp4D_eq_zero_on_open {m : ℕ} (P : ℕ) {U : Set (Fin m → Momentum)} (hU : IsOpen U)
    {ψ : SchwartzConfig m} (hψ : ∀ p ∈ U, ψ p = 0) :
    ∀ p ∈ U, timeDiffOp4D m P ψ p = 0 := by
  have h1 (j : Fin m) (φ : SchwartzConfig m) (hφ : ∀ p ∈ U, φ p = 0) :
      ∀ p ∈ U, oneSubTimeDerivCLM m j φ p = 0 := fun p hp => by
    change φ p - coordDerivCLM m j 0 φ p = 0
    have hev : (⇑φ : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hU.mem_nhds hp) hφ
    rw [hφ p hp, coordDerivCLM_eq_zero_of_eventually_zero j 0 hev, sub_zero]
  have hiter (j : Fin m) (k : ℕ) (φ : SchwartzConfig m) (hφ : ∀ p ∈ U, φ p = 0) :
      ∀ p ∈ U, iterCLM k (oneSubTimeDerivCLM m j) φ p = 0 := by
    induction k with
    | zero => exact hφ
    | succ k ih => exact h1 j _ ih
  exact foldl_preserves_open_zero (List.finRange m)
    (fun j => iterCLM (P + 2) (oneSubTimeDerivCLM m j))
    (fun j => hiter j (P + 2)) (ContinuousLinearMap.id ℂ _) (fun _ h => h) ψ hψ

/-- Action of `timeDiffOp4D m P` on a function that locally equals `g(p_sp) * exp (-∑ w_j p_j⁰)`
on an open set `U`. -/
lemma timeDiffOp4D_eval_exp_on_open {m : ℕ} (P : ℕ) {U : Set (Fin m → Momentum)} (hU : IsOpen U)
    (w : Fin m → ℂ) (g : (Fin m → Fin 3 → ℝ) → ℂ)
    {ψ : SchwartzConfig m}
    (hψ : ∀ p ∈ U, ψ p = g (fun j a => p j a.succ) * Complex.exp (-∑ j : Fin m, w j * (p j 0 : ℂ))) :
    ∀ p ∈ U, timeDiffOp4D m P ψ p =
      (∏ j : Fin m, (1 + w j) ^ (P + 2)) *
        (g (fun j a => p j a.succ) * Complex.exp (-∑ j : Fin m, w j * (p j 0 : ℂ))) := by
  have hstep (j : Fin m) (c : ℂ) (φ : SchwartzConfig m)
      (hφ : ∀ p ∈ U, φ p = c * (g (fun i a => p i a.succ) * Complex.exp (-∑ i : Fin m, w i * (p i 0 : ℂ)))) :
      ∀ p ∈ U, oneSubTimeDerivCLM m j φ p =
        ((1 + w j) * c) * (g (fun i a => p i a.succ) * Complex.exp (-∑ i : Fin m, w i * (p i 0 : ℂ))) := by
    intro p hp
    have hd_phi : HasDerivAt (fun t : ℝ => φ (p + t • basisVec4D m j 0)) (coordDerivCLM m j 0 φ p) 0 :=
      hasDerivAt_slice_coordDerivCLM j 0 φ p
    have hcont_line : Continuous (fun t : ℝ => p + t • basisVec4D m j 0) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0_mem : p + (0 : ℝ) • basisVec4D m j 0 ∈ U := by simpa using hp
    have hev_line : (fun t : ℝ => φ (p + t • basisVec4D m j 0)) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => (c * g (fun i a => p i a.succ) * Complex.exp (-∑ i : Fin m, w i * (p i 0 : ℂ))) *
          Complex.exp (-w j * (t : ℂ)) := by
      filter_upwards [(hU.preimage hcont_line).mem_nhds h0_mem] with t ht
      rw [hφ _ ht]
      have hsp : (fun i (a : Fin 3) => (p + t • basisVec4D m j 0) i a.succ) = fun i a => p i a.succ := by
        ext i a
        simp only [Pi.add_apply, Pi.smul_apply, basisVec4D, smul_eq_mul]
        by_cases hi : i = j
        · subst hi; simp [Fin.succ_ne_zero]
        · simp [Pi.single_eq_of_ne hi]
      have htime : (-∑ i : Fin m, w i * ((p + t • basisVec4D m j 0) i 0 : ℂ)) =
          (-∑ i : Fin m, w i * (p i 0 : ℂ)) + (-w j * (t : ℂ)) := by
        have hterm (i : Fin m) : ((p + t • basisVec4D m j 0) i 0 : ℂ) =
            (p i 0 : ℂ) + if i = j then (t : ℂ) else 0 := by
          by_cases hi : i = j
          · subst hi; simp [basisVec4D]
          · simp [basisVec4D, hi]
        simp_rw [hterm, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        ring
      rw [hsp, htime, Complex.exp_add]; ring
    have hd_rhs : HasDerivAt
        (fun t : ℝ => (c * g (fun i a => p i a.succ) * Complex.exp (-∑ i : Fin m, w i * (p i 0 : ℂ))) *
          Complex.exp (-w j * (t : ℂ)))
        ((c * g (fun i a => p i a.succ) * Complex.exp (-∑ i : Fin m, w i * (p i 0 : ℂ))) * (-w j)) 0 := by
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-w j * (t : ℂ))) (-w j) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => -w j * (t : ℂ)) (-w j) 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (-w j)
        simpa using hlin.cexp
      exact hexp.const_mul _
    have hcd : coordDerivCLM m j 0 φ p =
        (c * g (fun i a => p i a.succ) * Complex.exp (-∑ i : Fin m, w i * (p i 0 : ℂ))) * (-w j) :=
      (hd_phi.congr_of_eventuallyEq hev_line.symm).unique hd_rhs
    change φ p - coordDerivCLM m j 0 φ p = _
    rw [hφ p hp, hcd]; ring
  have hiter (j : Fin m) (k : ℕ) (c : ℂ) (φ : SchwartzConfig m)
      (hφ : ∀ p ∈ U, φ p = c * (g (fun i a => p i a.succ) * Complex.exp (-∑ i : Fin m, w i * (p i 0 : ℂ)))) :
      ∀ p ∈ U, iterCLM k (oneSubTimeDerivCLM m j) φ p =
        ((1 + w j) ^ k * c) * (g (fun i a => p i a.succ) * Complex.exp (-∑ i : Fin m, w i * (p i 0 : ℂ))) := by
    induction k with
    | zero => intro p hp; simpa [iterCLM] using hφ p hp
    | succ k ih =>
      intro p hp
      rw [iterCLM_succ_apply, hstep j ((1 + w j) ^ k * c) _ ih p hp, pow_succ']; ring
  have hfold : ∀ (L : List (Fin m)) (c : ℂ) (acc : SchwartzConfig m →L[ℂ] SchwartzConfig m),
      (∀ p ∈ U, acc ψ p = c * (g (fun i a => p i a.succ) * Complex.exp (-∑ i : Fin m, w i * (p i 0 : ℂ)))) →
      ∀ p ∈ U, (L.foldl (fun a j => (iterCLM (P + 2) (oneSubTimeDerivCLM m j)).comp a) acc) ψ p =
        ((L.map fun j => (1 + w j) ^ (P + 2)).prod * c) *
          (g (fun i a => p i a.succ) * Complex.exp (-∑ i : Fin m, w i * (p i 0 : ℂ))) := by
    intro L
    induction L with
    | nil => intro c acc hacc p hp; simpa using hacc p hp
    | cons j rest ih =>
      intro c acc hacc p hp
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      have h1 := ih ((1 + w j) ^ (P + 2) * c) ((iterCLM (P + 2) (oneSubTimeDerivCLM m j)).comp acc)
        (hiter j (P + 2) c (acc ψ) hacc) p hp
      exact h1.trans (by ring)
  intro p hp
  have hres := hfold (List.finRange m) 1 (ContinuousLinearMap.id ℂ _) (fun q hq => by simpa using hψ q hq) p hp
  have hprod : ((List.finRange m).map fun j => (1 + w j) ^ (P + 2)).prod =
      ∏ j : Fin m, (1 + w j) ^ (P + 2) := by
    rw [← Fin.prod_univ_def]
  rw [hprod, mul_one] at hres
  exact hres

/-- Pointwise decay of any `φ : SchwartzConfig m` in time and spatial coordinates. -/
lemma norm_schwartzConfig_coord_decay {m : ℕ} (A B : ℕ) (φ : SchwartzConfig m)
    (E_vec : Fin m → ℝ) (p_sp : Fin m → Fin 3 → ℝ) :
    ‖φ (joinTimeSpace4D m E_vec p_sp)‖ ≤
      (∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ A) *
      (∏ j : Fin m, ∏ a : Fin 3, (1 + |p_sp j a|)⁻¹ ^ B) *
      ∑ k ∈ Finset.range (m * A + 3 * m * B + 1),
        ((Nat.choose (m * A + 3 * m * B) k : ℝ) * SchwartzMap.seminorm ℂ k 0 φ) := by
  let p : Fin m → Momentum := joinTimeSpace4D m E_vec p_sp
  let N : ℕ := m * A + 3 * m * B
  have hp_time (j : Fin m) : |E_vec j| ≤ ‖p‖ := by
    have h1 : ‖p j 0‖ ≤ ‖p j‖ := norm_le_pi_norm (p j) 0
    have h2 : ‖p j‖ ≤ ‖p‖ := norm_le_pi_norm p j
    simpa [p, joinTimeSpace4D_apply_zero, Real.norm_eq_abs] using h1.trans h2
  have hp_sp (j : Fin m) (a : Fin 3) : |p_sp j a| ≤ ‖p‖ := by
    have h1 : ‖p j a.succ‖ ≤ ‖p j‖ := norm_le_pi_norm (p j) a.succ
    have h2 : ‖p j‖ ≤ ‖p‖ := norm_le_pi_norm p j
    simpa [p, joinTimeSpace4D_apply_succ, Real.norm_eq_abs] using h1.trans h2
  have hprod_le : (∏ j : Fin m, (1 + |E_vec j|) ^ A) *
      (∏ j : Fin m, ∏ a : Fin 3, (1 + |p_sp j a|) ^ B) ≤ (1 + ‖p‖) ^ N := by
    have ht : (∏ j : Fin m, (1 + |E_vec j|) ^ A) ≤ (1 + ‖p‖) ^ (m * A) := by
      calc (∏ j : Fin m, (1 + |E_vec j|) ^ A)
          ≤ ∏ _j : Fin m, (1 + ‖p‖) ^ A :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun j _ =>
              pow_le_pow_left₀ (by positivity) (by linarith [hp_time j]) A
        _ = ((1 + ‖p‖) ^ A) ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = (1 + ‖p‖) ^ (m * A) := by rw [← pow_mul, mul_comm]
    have hs : (∏ j : Fin m, ∏ a : Fin 3, (1 + |p_sp j a|) ^ B) ≤ (1 + ‖p‖) ^ (3 * m * B) := by
      calc (∏ j : Fin m, ∏ a : Fin 3, (1 + |p_sp j a|) ^ B)
          ≤ ∏ _j : Fin m, ∏ _a : Fin 3, (1 + ‖p‖) ^ B :=
            Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) fun j _ =>
              Finset.prod_le_prod (fun _ _ => by positivity) fun a _ =>
                pow_le_pow_left₀ (by positivity) (by linarith [hp_sp j a]) B
        _ = (((1 + ‖p‖) ^ B) ^ 3) ^ m := by
            simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = (1 + ‖p‖) ^ (3 * m * B) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    exact (mul_le_mul ht hs (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
      (by positivity)).trans_eq (by rw [← pow_add])
  have hbinom : (1 + ‖p‖) ^ N * ‖φ p‖ ≤
      ∑ k ∈ Finset.range (N + 1), ((Nat.choose N k : ℝ) * SchwartzMap.seminorm ℂ k 0 φ) := by
    rw [add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [one_pow, mul_one, mul_comm (‖p‖ ^ k), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ k 0 φ p
  have hpos1 : 0 < ∏ j : Fin m, (1 + |E_vec j|) ^ A :=
    Finset.prod_pos fun _ _ => pow_pos (by positivity) A
  have hpos2 : 0 < ∏ j : Fin m, ∏ a : Fin 3, (1 + |p_sp j a|) ^ B :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => pow_pos (by positivity) B
  have hinv_eq :
      (∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ A) * (∏ j : Fin m, ∏ a : Fin 3, (1 + |p_sp j a|)⁻¹ ^ B) =
      ((∏ j : Fin m, (1 + |E_vec j|) ^ A) * (∏ j : Fin m, ∏ a : Fin 3, (1 + |p_sp j a|) ^ B))⁻¹ := by
    rw [mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
    congr 1
    · exact Finset.prod_congr rfl fun j _ => inv_pow _ _
    · exact Finset.prod_congr rfl fun j _ => by
        rw [← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun a _ => inv_pow _ _
  rw [hinv_eq]
  have hle := (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg (φ p))).trans hbinom
  have h1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (mul_pos hpos1 hpos2).le)
  rwa [← mul_assoc, inv_mul_cancel₀ (mul_pos hpos1 hpos2).ne', one_mul] at h1

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
